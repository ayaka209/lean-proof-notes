import Lean
import Lean.Elab.Frontend
import Lean.Widget.TaggedText

open Lean Elab

namespace ProofReader

structure Span where
  startByte : Nat
  endByte : Nat
  firstLine : Nat
  lastLine : Nat
  deriving ToJson

def spanOf (map : FileMap) (stx : Syntax) : Option Span := do
  let r ← stx.getRange? true
  guard (r.start < r.stop)
  return ⟨r.start.byteIdx, r.stop.byteIdx, (map.toPosition r.start).line,
    (map.toPosition r.stop).line⟩

structure Step where
  span : Span
  kind : String
  before : Array String
  after : Array String
  deriving ToJson

structure Reference where
  span : Span
  name : String
  localVar : Bool
  binding : Option String
  deriving ToJson

structure Events where
  steps : Array Step := #[]
  references : Array Reference := #[]
  calls : Array Json := #[]
  goalLinks : Array Json := #[]
  eliminations : Array Json := #[]
  constructions : Array Json := #[]
  deriving ToJson, Inhabited

def goals (ctx : ContextInfo) (mctx : MetavarContext) (ids : List MVarId) : IO (Array String) :=
  { ctx with mctx }.runMetaM {} do
    ids.toArray.mapM fun id => do return (← Meta.ppGoal id).pretty

/-- Inspect a fully instantiated application. The proof arguments carry the
    premises actually supplied, including those inferred by the elaborator. -/
abbrev Anchors := Std.HashMap Name (Array Span)

partial def collectAnchors (tree : InfoTree) (map : FileMap) (acc : Anchors) : Anchors := Id.run do
  match tree with
  | .hole _ => return acc
  | .context _ child => return collectAnchors child map acc
  | .node info children =>
    let mut found := acc
    if let .ofTermInfo t := info then
      if t.stx.isIdent && !t.isBinder then
        if let some s := spanOf map t.stx then
          let head := t.expr.getAppFn
          if head.isConst || head.isFVar then
            let key := if head.isConst then head.constName! else head.fvarId!.name
            found := found.insert key ((found.getD key #[]).push s)
    return children.foldl (fun a c => collectAnchors c map a) found

def observeCall (expr : Expr) (focus : String) (span : Span) (anchors : Anchors) : MetaM (Option Json) := do
  let expr := (← instantiateMVars expr).consumeMData
  unless expr.isApp && !expr.hasMVar do return none
  let fn := expr.getAppFn
  let (name, localVar) ← match fn with
    | .const n _ => pure (n, false)
    | .fvar id => pure ((← id.getDecl).userName, true)
    | _ => return none
  unless focus.isEmpty || focus == name.toString || focus == (privateToUserName name).toString do return none
  let key := if localVar then fn.fvarId!.name else name
  let sites := (anchors.getD key #[]).filter fun s =>
    span.startByte <= s.startByte && s.endByte <= span.endByte
  let some site := sites[0]? | return none
  unless sites.all (fun s => s.startByte == site.startByte && s.endByte == site.endByte) do return none
  let result ← Meta.inferType expr
  unless ← Meta.isProp result do return none
  let mut signature ← Meta.inferType fn
  let mut args := #[]
  for value in expr.getAppArgs do
    let .forallE param ty body bi ← Meta.whnf signature | return none
    unless bi.isInstImplicit do
      args := args.push <| Json.mkObj [
        ("parameter", toJson param.toString), ("value", toJson (← Meta.ppExpr value).pretty),
        ("valueId", toJson (if value.isFVar then some value.fvarId!.name.toString else none)),
        ("type", toJson (← Meta.ppExpr ty).pretty), ("premise", toJson (← Meta.isProp ty))]
    signature := body.instantiate1 value
  return some <| Json.mkObj [("span", toJson span), ("name", toJson name.toString),
    ("localVar", toJson localVar), ("binding", toJson key.toString), ("site", toJson site),
    ("arguments", Json.arr args),
    ("result", toJson (← Meta.ppExpr result).pretty)]

partial def walk (tree : InfoTree) (ctx? : Option ContextInfo) (events : IO.Ref Events)
    (focus : String) (anchors : Anchors) : IO Unit := do
  match tree with
  | .hole _ => pure ()
  | .context c child => walk child (c.mergeIntoOuter? ctx?) events focus anchors
  | .node info children =>
    if let some ctx := ctx? then
      if let some span := spanOf ctx.fileMap info.stx then
        match info with
        | .ofTacticInfo t =>
          let before ← goals ctx t.mctxBefore t.goalsBefore
          let after ← goals ctx t.mctxAfter t.goalsAfter
          events.modify fun e => { e with steps := e.steps.push ⟨span, t.stx.getKind.toString, before, after⟩ }
          if let [g] := t.goalsBefore then
              let link := Json.mkObj [("span", toJson span), ("kind", toJson t.stx.getKind.toString),
                ("goal", toJson g.name.toString), ("target", toJson before[0]!),
                ("children", toJson (t.goalsAfter.map fun id => id.name.toString)),
                ("childTargets", toJson (after.map fun s => (s.splitOn "⊢").getLast!))]
              events.modify fun e => { e with goalLinks := e.goalLinks.push link }
              let lctx := (t.mctxBefore.decls.find! g).lctx
              if t.stx.getKind == `Lean.Parser.Tactic.rcases then
                if let [child] := t.goalsAfter then
                  let next := (t.mctxAfter.decls.find! child).lctx
                  let fresh ← ctx.runMetaM next do
                    let mut facts := #[]
                    for d in next do
                      unless (lctx.find? d.fvarId).isSome || d.isImplementationDetail do
                        facts := facts.push <| Json.mkObj [("id", toJson d.fvarId.name.toString),
                          ("name", toJson d.userName.toString), ("type", toJson (← Meta.ppExpr d.type).pretty)]
                    return facts
                  let elim := Json.mkObj [("span", toJson span), ("facts", Json.arr fresh),
                    ("subject", toJson (spanOf ctx.fileMap t.stx[1]))]
                  events.modify fun e => { e with eliminations := e.eliminations.push elim }
              if let some assignment := t.mctxAfter.eAssignment.find? g then
                let call? ← ctx.runMetaM lctx do observeCall assignment focus span anchors
                if let some call := call? then
                  let call := if t.goalsAfter.isEmpty then
                    call.setObjVal! "closedGoal" (toJson g.name.toString) else call
                  events.modify fun e => { e with calls := e.calls.push call }
                if assignment.getAppFn.isConstOf ``Exists.intro && assignment.getAppNumArgs == 4 then
                  let witness := assignment.getAppArgs[2]!
                  let use ← ctx.runMetaM lctx do
                    let w ← instantiateMVars witness
                    return Json.mkObj [("span", toJson span), ("goal", toJson g.name.toString),
                      ("witness", toJson (← Meta.ppExpr w).pretty),
                      ("inputs", toJson ((collectFVars {} w).fvarIds.map fun id => id.name.toString))]
                  events.modify fun e => { e with constructions := e.constructions.push use }
        | .ofTermInfo t =>
          if t.expr.isApp && !t.isBinder then
            if let some call ← ctx.runMetaM t.lctx (observeCall t.expr focus span anchors) then
              events.modify fun e => { e with calls := e.calls.push call }
          if t.stx.isIdent && !t.isBinder then
            let ref? := match t.expr.getAppFn with
              | .const n _ => some (n, false)
              | .fvar id => (t.lctx.find? id).map fun (d : LocalDecl) => (d.userName, true)
              | _ => none
            if let some (n, localVar) := ref? then
              let binding := if localVar then some t.expr.getAppFn.fvarId!.name.toString else none
              events.modify fun e => { e with references := e.references.push ⟨span, n.toString, localVar, binding⟩ }
        | _ => pure ()
    for child in children do walk child (info.updateContext? ctx?) events focus anchors

/-- Recognize a proof built from local hypotheses and applications of proved
    theorems in this module. Conjunction introduction can join two such proofs. -/
partial def citationProof? (env : Environment) (proof : Expr) : MetaM (Option (Array Name)) := do
  let proof := proof.consumeMData
  if proof.isFVar then return some #[]
  let .const n _ := proof.getAppFn | return none
  let mut refs := #[]
  if n != ``And.intro then
    let some (.thmInfo _) := env.find? n | return none
    if (env.getModuleIdxFor? n).isSome then return none
    refs := refs.push n
  for arg in proof.getAppArgs do
    if ← Meta.isProof arg then
      let some more ← citationProof? env arg | return none
      refs := refs ++ more
  return some refs

def declarations (env : Environment) : MetaM (Array Json) := do
  let mut result := #[]
  for (n, ci) in env.constants.map₂.toList do
    let .thmInfo thm := ci | continue
    let some r ← findDeclarationRanges? n | continue
    let deps := thm.value.getUsedConstants.qsort Name.lt
    let mut imported := #[]
    for dep in deps do
      let some idx := env.getModuleIdxFor? dep | continue
      let some lemmaInfo := env.find? dep | continue
      -- In module mode an imported theorem may be exposed as an axiom with its original type.
      unless ← Meta.isProp lemmaInfo.type do continue
      let loc ← findDeclarationRanges? dep
      imported := imported.push <| Json.mkObj [
        ("name", toJson dep.toString), ("module", toJson env.header.moduleNames[idx]!.toString),
        ("line", toJson (loc.map fun l => l.selectionRange.pos.line)),
        ("signature", toJson (← Meta.ppExpr lemmaInfo.type).pretty)]
    let citations ← Meta.lambdaTelescope thm.value fun _ body => citationProof? env body
    result := result.push <| Json.mkObj [
      ("citationProof", toJson (citations.map (·.map Name.toString))),
      ("name", toJson n.toString), ("display", toJson (privateToUserName n).toString),
      ("firstLine", toJson r.range.pos.line), ("lastLine", toJson r.range.endPos.line),
      ("signature", toJson (← Meta.ppExpr thm.type).pretty),
      ("constants", toJson (deps.map Name.toString)), ("importedTheorems", Json.arr imported),
      ("axioms", toJson ((← collectAxioms n).map Name.toString))]
  return result

private def truthValue? (e : Expr) : MetaM (Option Name) := do
  let .const name _ := e.getAppFn | return none
  if name == ``True || name == ``False then return some name
  let env ← getEnv
  let recursor := match env.find? name with | some (.recInfo _) => true | _ => false
  unless recursor || Lean.isAuxRecursor env name || Lean.isNoConfusion env name do return none
  unless ← Meta.isProp e do return none
  let reduced ← Meta.withTransparency .all (Meta.whnf e)
  if reduced.isConstOf ``True then return some ``True
  if reduced.isConstOf ``False then return some ``False
  return none

/-- Expose a stored function when a registered function coercion is
    definitionally equal to that constructor field. -/
private structure OperatorOperand where
  position : Nat
  start : Nat
  stop : Nat
  role : String := "argument"
  path : Array Nat := #[]
  via : Array String := #[]
  deriving Inhabited, BEq, ToJson, FromJson

private structure CheckedOperator where
  declaration : String
  symbol : String
  start : Nat
  stop : Nat
  operands : Array OperatorOperand
  typeApplication : Bool
  frame : Array String
  deriving BEq, ToJson, FromJson

abbrev NotationIndex := Std.HashMap String (Array CheckedOperator)

private def captureNotation (index : IO.Ref NotationIndex) (action : MetaM α) : MetaM α := do
  let start := (← getTraces).size
  let result ← action
  let traces ← getTraces
  for i in [start:traces.size] do
    let .tagged `ProofReader.checkedNotation (.ofFormatWithInfos { fmt := .text data, .. }) := traces[i]!.msg | continue
    if let .ok (text, operators) := (Json.parse data >>= fromJson? : Except String (String × Array CheckedOperator)) then
      index.modify fun index =>
        index.insert text (operators.foldl (fun xs op => if xs.contains op then xs else xs.push op)
          (index.getD text #[]))
  return result

private def textRange (text : String) (start stop : Nat) : String :=
  ((text.drop start).take (stop - start)).toString

private def operatorAt (text : String) (info : Elab.TermInfo) (tag start stop : Nat)
    (children : Array (Nat × Nat × Nat)) : MetaM (Option CheckedOperator) := do
  let expr := info.expr.consumeMData
  let fn := expr.getAppFn
  let some declaration := fn.constName? | return none
  let size := expr.getAppNumArgs
  unless size > 0 && !children.isEmpty do return none
  let positions := (Array.range size).map fun i => (SubExpr.Pos.pushNaryArg size i tag).asNat
  -- The symbol can carry a tag for the head with some hidden arguments applied.
  let heads := (Array.range size).map fun i => (SubExpr.Pos.pushNaryFn (i + 1) tag).asNat
  let children := children.filter (fun (child, _, _) => !heads.contains child)
  unless !children.isEmpty do return none
  let operands : Array OperatorOperand := children.filterMap fun (child, first, last) =>
    (positions.findIdx? (· == child)).map (fun i => { position := i, start := first, stop := last, path := #[i] })
  unless operands.size == children.size do return none
  let before := (textRange text start operands[0]!.start).trimAscii.toString
  let after := (textRange text operands.back!.stop stop).trimAscii.toString
  let wrappers := before.toList.takeWhile (· == '(') |>.length
  unless (after.toList.reverse.takeWhile (· == ')')).length == wrappers do return none
  let before := (before.drop wrappers).toString.trimAscii.toString
  let after := (after.take (after.length - wrappers)).toString.trimAscii.toString
  let middle := (Array.range (operands.size - 1)).map fun i =>
    (textRange text operands[i]!.stop operands[i+1]!.start).trimAscii.toString
  let frame := #[before] ++ middle ++ #[after]
  let markers := frame.filter (!·.isEmpty)
  -- A symbolic frame is made of fixed tokens between checked operands.
  -- Leave ordinary named applications and grouping to the formula parser.
  unless !markers.isEmpty && markers.all (fun part =>
      !part.toList.any Char.isWhitespace && part.toList.head?.any
        (fun c => !c.isAlphanum && !(['.', '(', ')', '[', ']', '{', '}', ','].contains c))) do
    return none
  let parameters ← Meta.getFunInfoNArgs fn size
  unless (Array.range size).all (fun i => !parameters.paramInfo[i]!.isExplicit ||
      operands.any (·.position == i)) do return none
  return some ⟨declaration.toString, " ".intercalate markers.toList, start, stop, operands,
    (← Meta.inferType expr).consumeMData.isSort, frame⟩

/-- Delaborators can print an argument of a nested application, for example
    the measure inside a filter. Keep the entire checked route to that argument. -/
private partial def visibleArgument? (e : Expr) (pos : SubExpr.Pos) (target : Nat)
    (arg : OperatorOperand) : Option OperatorOperand := do
  if pos.asNat == target then return arg
  guard (pos.depth < SubExpr.Pos.depth target)
  let e := e.consumeMData
  let some head := e.getAppFn.constName? | none
  let args := e.getAppArgs
  for i in [:args.size] do
    let next := SubExpr.Pos.pushNaryArg args.size i pos
    if let some found := visibleArgument? args[i]! next target
        { arg with path := arg.path.push i, via := arg.via.push head.toString } then
      return found
  none

/-- A binder notation prints the local variable, optional type and body in
    separate spans. Match the body and variable to the actual lambda before
    accepting a scope. No inference from a glyph or a declaration name. -/
private def binderOperator? (text : String) (infos : SubExpr.PosMap Elab.Info)
    (info : Elab.TermInfo) (tag start stop : Nat) (children : Array (Nat × Nat × Nat)) :
    MetaM (Option CheckedOperator) := do
  let e := info.expr.consumeMData
  let some head := e.getAppFn.constName? | return none
  let args := e.getAppArgs
  unless children.size >= 2 && args.any (·.consumeMData.isLambda) do return none
  let some (variableTag, first, last) := children[0]? | return none
  let some (.ofTermInfo v) := infos.get? variableTag | return none
  unless v.expr.isFVar do return none
  let marker := (textRange text start first).trimAscii.toString
  let symbol := ((marker.dropWhile (· == '(')).toString.dropEndWhile (· == '(')).toString.trimAscii.toString
  unless !symbol.isEmpty && !symbol.toList.any Char.isWhitespace &&
      !symbol.toList.head!.isAlphanum do return none
  let positions := (Array.range args.size).map fun i => SubExpr.Pos.pushNaryArg args.size i tag
  for i in [:args.size] do
    let .lam _ _ body _ := args[i]!.consumeMData | continue
    let domainPos := positions[i]!.pushBindingDomain.asNat
    let bodyPos := positions[i]!.pushBindingBody.asNat
    unless children.any (·.1 == bodyPos) do continue
    let some (.ofTermInfo b) := infos.get? bodyPos | continue
    unless (body.instantiate1 v.expr).consumeMData == b.expr.consumeMData do continue
    let mut operands : Array OperatorOperand := #[{ position := i, start := first, stop := last,
                                                    role := "binder", path := #[i] }]
    for (child, a, z) in children.extract 1 children.size do
      if child == domainPos || child == bodyPos then
        operands := operands.push { position := i, start := a, stop := z, path := #[i],
                                    role := if child == domainPos then "domain" else "body" }
      else
        let mut found := none
        for j in [:args.size] do
          if j != i then
            if let some arg := visibleArgument? args[j]! positions[j]! child
                { position := j, start := a, stop := z, path := #[j] } then
              found := some arg
              break
        let some arg := found | return none
        operands := operands.push arg
    let parameters ← Meta.getFunInfoNArgs e.getAppFn args.size
    unless (Array.range args.size).all (fun j => !parameters.paramInfo[j]!.isExplicit ||
        operands.any (·.position == j)) do return none
    let mut frame := #[marker]
    for j in [1:operands.size] do
      frame := frame.push (textRange text operands[j-1]!.stop operands[j]!.start).trimAscii.toString
    frame := frame.push (textRange text operands.back!.stop stop).trimAscii.toString
    return some ⟨head.toString, symbol, start, stop, operands,
      (← Meta.inferType e).consumeMData.isSort, frame⟩
  return none

private def recordNotation (text : String) (start stop : Nat) (ops : Array CheckedOperator) : MetaM Unit := do
  unless ops.isEmpty do
    let localOps := ops.map fun op =>
      let operands := op.operands.map fun a => { a with start := a.start - start, stop := a.stop - start }
      { op with start := op.start - start, stop := op.stop - start, operands := operands }
    let surface := textRange text start stop
    let data := (toJson (surface, localOps)).compress
    modifyTraces (·.push { ref := .missing, msg := .tagged `ProofReader.checkedNotation (.ofFormat (.text data)) })

private partial def taggedOperators (text : String) (infos : SubExpr.PosMap Elab.Info)
    (start : Nat) (tagged : Widget.TaggedText (Nat × Nat)) :
    MetaM (Nat × Array (Nat × Nat × Nat) × Array CheckedOperator) := do
  match tagged with
  | .text s => return (start + s.length, #[], #[])
  | .append parts =>
    let mut stop := start
    let mut children := #[]
    let mut ops := #[]
    for part in parts do
      let (next, more, found) ← taggedOperators text infos stop part
      stop := next
      children := children ++ more
      ops := ops ++ found
    return (stop, children, ops)
  | .tag (tag, _) content =>
    let (stop, children, ops) ← taggedOperators text infos start content
    let mut ops := ops
    if let some (.ofTermInfo info) := infos.get? tag then
      let operator ← try Meta.withLCtx' info.lctx do
        if let some op ← operatorAt text info tag start stop children then pure (some op)
        else binderOperator? text infos info tag start stop children
      catch _ => pure none
      if let some op := operator then
        ops := ops.push op
      recordNotation text start stop ops
    return (stop, #[(tag, start, stop)], ops)

private def printCheckedFormula (expr : Expr) : MetaM String := do
  let printed ← PrettyPrinter.ppExprWithInfos expr
  let tagged := Widget.TaggedText.prettyTagged printed.fmt
  let text := tagged.stripTags
  let (stop, _, ops) ← taggedOperators text printed.infos 0 tagged
  recordNotation text 0 stop ops
  return text

private def reduceStoredFunctions (e : Expr) : MetaM Expr := do
  let registered ← e.getUsedConstants.filterM fun name => do
    return (← Meta.getCoeFnInfo? name).any (·.type == .coeFun)
  if registered.isEmpty then return e
  Meta.transform e (skipConstInApp := true) (pre := fun term => do
    let .const name _ := term.getAppFn | return .continue
    unless registered.contains name do return .continue
    let some cast ← Meta.getCoeFnInfo? name | return .continue
    let args := term.getAppArgs
    unless args.size >= cast.numArgs do return .continue
    let owner := args[cast.coercee]!.consumeMData
    let .const constructor _ := owner.getAppFn | return .continue
    let some (.ctorInfo info) := (← getEnv).find? constructor | return .continue
    let fn := mkAppN term.getAppFn (args.extract 0 cast.numArgs)
    let ownerArgs := owner.getAppArgs
    for field in ownerArgs.extract info.numParams ownerArgs.size do
      if ← Meta.withNewMCtxDepth <| Meta.withTransparency .all <| Meta.isDefEq field fn then
        return .visit (mkAppN field (args.extract cast.numArgs args.size))
    return .continue)

/-- Print logical binders from their elaborated types. All other expressions
    keep Lean's own notation (including notation declared by the module). -/
partial def formula (e : Expr) : MetaM String := do
  let e := e.consumeMData
  if let some truth ← truthValue? e then return truth.toString
  if let .forallE n dom body bi := e then
    let d ← formula dom
    if !body.hasLooseBVar 0 && (← Meta.isProp dom) && (← Meta.isProp e) then
      return s!"({d} => {← formula body})"
    let n := (← getLCtx).getUnusedName (if n.isAnonymous then `x else n.eraseMacroScopes)
    return ← Meta.withLocalDecl n bi dom fun v => do
      let name := (← Meta.ppExpr v).pretty
      let b ← formula (body.instantiate1 v)
      let logical ← Meta.isProp e
      if !logical && !body.hasLooseBVar 0 then return s!"({d} → {b})"
      let binder := if logical then "∀" else "Π"
      return s!"({binder} ({name} : {d}), {b})"
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``HEq then
    if let #[left, _, right, _] := args then
      if (← Meta.isProp left) && (← Meta.isProp right) then
        -- For two proofs, heterogeneous equality is equivalence of their propositions.
        return s!"({← formula left} ≃ₚ {← formula right})"
  if (fn.isConstOf ``autoParam || fn.isConstOf ``optParam) && args.size == 2 then
    return ← formula args[0]!
  if (fn.isConstOf ``outParam || fn.isConstOf ``semiOutParam) && args.size == 1 then
    return ← formula args[0]!
  if fn.isConstOf ``Not && args.size == 1 then return s!"(¬ {← formula args[0]!})"
  if args.size == 2 then
    for (c, symbol) in [(``Iff, "<=>"), (``And, "∧"), (``Or, "∨")] do
      if fn.isConstOf c then
        return s!"({← formula args[0]!} {symbol} {← formula args[1]!})"
    if fn.isConstOf ``Exists then
      let p := args[1]!
      let n := if p.isLambda then p.bindingName! else `x
      let n := (← getLCtx).getUnusedName (if n.isAnonymous then `x else n.eraseMacroScopes)
      return ← Meta.withLocalDeclD n args[0]! fun v => do
        return s!"(∃ {(← Meta.ppExpr v).pretty} : {← formula args[0]!} s.t. {← formula (mkApp p v).headBeta})"
  let e ← reduceStoredFunctions e
  return ← withOptions (fun o =>
    ((o.setBool `pp.fieldNotation false).setBool `pp.fieldNotation.generalized false)
      |>.setBool `pp.deepTerms true |>.setBool `pp.proofs false |>.setBool `pp.proofs.withType true)
     (printCheckedFormula e)

/-- An inherited instance can arrive through intervening instance definitions.
    Compare it with Lean's actual parent projection from the candidate binder. -/
private def parentSource? (e : Expr) (required : Name) : MetaM (Option (FVarId × List Name)) := do
  let env ← getEnv
  for id in (Lean.collectFVars {} e).fvarIds do
    let localDecl ← id.getDecl
    unless localDecl.binderInfo.isInstImplicit do continue
    let some structureName := localDecl.type.getAppFn.constName? | continue
    let some path := Lean.getPathToBaseStructure? env required structureName | continue
    let sameInstance ← Meta.withNewMCtxDepth do
      let mut parent := mkFVar id
      for projection in path do
        let ty ← Meta.whnf (← Meta.inferType parent)
        let .const _ levels := ty.getAppFn | return false
        parent := mkApp (mkAppN (.const projection levels) ty.getAppArgs) parent
      Meta.withTransparency .all (Meta.isDefEq e parent)
    if sameInstance then return some (id, path)
  return none

private def structureBinding? (ty : Expr) : MetaM (Option Json) := do
  let some name := ty.getAppFn.constName? | return none
  unless Lean.isClass (← getEnv) name do return none
  let args := ty.getAppArgs
  let info ← getConstInfo name
  Meta.forallTelescope info.type fun params _ => do
    unless args.size == params.size do return none
    let mut carrier := none
    let mut requirements := #[]
    for i in [:params.size] do
      let param ← params[i]!.fvarId!.getDecl
      let arg := args[i]!
      if param.binderInfo.isInstImplicit then
        let some required := (← Meta.inferType arg).getAppFn.constName? | return none
        let source ← parentSource? arg required
        requirements := requirements.push (Json.mkObj [("class", toJson required.toString),
          ("source", toJson (source.map fun (id, _) => id.name.toString)),
          ("projections", toJson (source.map fun (_, path) => path.map Name.toString))])
      else
        unless carrier.isNone && param.type.isSort && arg.isFVar do return none
        carrier := some arg.fvarId!
    let some subject := carrier | return none
    return some <| Json.mkObj [("class", toJson name.toString), ("carrier", toJson subject.name.toString),
      ("inputs", toJson requirements)]

/-- The sole proof field of a proposition-valued structure gives its law.
    Unfold aliases and operation parameters, while keeping the actual local instances. -/
private def structureLaw? (ty : Expr) : MetaM (Option String) := do
  unless ← Meta.isProp ty do return none
  let expanded ← Meta.withTransparency .all (Meta.whnf ty)
  let .const name levels := expanded.getAppFn | return none
  let env ← getEnv
  unless Lean.isStructure env name && (Lean.getStructureParentInfo env name).isEmpty do return none
  let ctor := Lean.getStructureCtor env name
  let args := expanded.getAppArgs
  unless ctor.numFields == 1 && ctor.numParams == args.size do return none
  let args ← args.mapM fun arg => do
    if arg.isApp && (← Meta.inferType arg).isForall then Meta.withTransparency .all (Meta.whnf arg)
    else pure arg
  let signature ← Meta.inferType (mkAppN (mkConst ctor.name levels) args)
  let .forallE _ law result _ := signature | return none
  unless !result.hasLooseBVar 0 && (← Meta.isProp law) do return none
  unless ← Meta.withTransparency .all (Meta.isDefEq ty result) do return none
  -- Expose quantified aliases while retaining the notation of atomic laws.
  let unfolded ← Meta.withTransparency .all (Meta.whnf law)
  let law := if unfolded.isForall then unfolded else law
  return some (← formula (← Core.betaReduce law))

def mathBinder (d : LocalDecl) (structureDocs := false) : MetaM Json := do
  let ty ← instantiateMVars d.type
  let prop ← Meta.isProp ty
  let mut fields := [("id", toJson d.fvarId.name.toString),
    ("name", toJson (← Meta.ppExpr (mkFVar d.fvarId)).pretty), ("type", toJson (← formula ty)),
    ("kind", toJson (if d.binderInfo.isInstImplicit then "class" else if prop then "hyp" else "var")),
    ("explicit", toJson d.binderInfo.isExplicit),
    ("value", toJson (← d.value?.mapM formula))]
  if !d.binderInfo.isExplicit && !d.binderInfo.isInstImplicit then
    let head := (← Meta.whnf ty).getAppFn.constName?
    if head.any (Lean.isClass (← getEnv)) then
      fields := ("classParameter", toJson true) :: fields
  if structureDocs && d.binderInfo.isInstImplicit then
    if let some binding ← structureBinding? ty then
      fields := ("structure", binding) :: fields
    if let some law ← structureLaw? ty then
      fields := ("structureLaw", toJson law) :: fields
  return Json.mkObj fields

/-- A displayed operator is evidence for a structure field only if its elaborated
    term reduces to that field on the same local instance and fresh operands. -/
private def projectionSymbol? (instances : Array Expr) (e : Expr) : MetaM (Option (FVarId × Json)) := do
  unless e.isApp && instances.any (fun i => e.containsFVar i.fvarId!) do return none
  let reduced ← Meta.withTransparency .all (Meta.whnf e)
  let .proj structureName field owner := reduced.getAppFn | return none
  unless instances.contains owner do return none
  let env ← getEnv
  let some info := Lean.getStructureInfo? env structureName | return none
  unless info.fieldNames.size == 1 && info.parentInfo.isEmpty do return none
  let some projection := info.getProjFn? field | return none
  let projectionType ← Meta.inferType reduced.getAppFn
  if ← Meta.isProp projectionType then return none
  let arity ← Meta.forallTelescope projectionType fun xs _ => pure xs.size
  unless arity == reduced.getAppNumArgs && arity ≤ 2 do return none

  let op := e.getAppFn
  let args := e.getAppArgs
  let mut signature ← Meta.inferType op
  let mut positions := #[]
  let mut operands := #[]
  for i in [:args.size] do
    let .forallE _ domain rest binder ← Meta.whnf signature | return none
    -- A numeral can carry a literal index. An application with an explicit
    -- operand that happens to reduce to a constant is not a notation for it.
    if arity == 0 && binder.isExplicit && args[i]!.consumeMData != owner then
      let .lit _ := args[i]!.consumeMData | return none
    if arity != 0 && binder.isExplicit then
      let tag := (← getLCtx).getUnusedName (Name.mkSimple s!"proofSymbolOperand{i}")
      positions := positions.push i
      operands := operands.push (tag, domain)
    signature := rest.instantiate1 args[i]!
  unless operands.size == arity do return none
  Meta.withLocalDeclsDND operands fun xs => do
    let mut newArgs := args
    for i in [:positions.size] do
      newArgs := newArgs.set! positions[i]! xs[i]!
    let rebuilt := mkAppN op newArgs
    Meta.check rebuilt
    let checked ← Meta.withTransparency .all (Meta.whnf rebuilt)
    unless checked.getAppFn == reduced.getAppFn do return none
    let projected := checked.getAppArgs
    unless projected.size == xs.size && xs.all projected.contains do return none
    let surface := (← Meta.ppExpr rebuilt).pretty
    let tags ← xs.mapM fun x => do return (← Meta.ppExpr x).pretty
    let inputs ← operands.mapM fun (_, ty) => formula ty
    let observedOperands ← positions.mapM fun i => formula args[i]!
    let result ← Meta.inferType rebuilt
    return some (owner.fvarId!, Json.mkObj [("projection", toJson projection.toString),
      ("surface", toJson surface), ("operands", toJson tags), ("inputs", toJson inputs),
      ("projectionOrder", toJson (projected.map fun x => xs.toList.idxOf x)),
      ("result", toJson (← formula result)), ("relation", toJson (result == .sort .zero)),
      ("observed", toJson (← formula e)), ("observedOperands", toJson observedOperands)])

private structure CheckedFunctionFamily where
  witness : Expr
  carrier : Expr
  domain : Expr
  codomain : Expr
  function : Expr
  coercion : Name
  injectivity : Name

/-- Recover an injective interpretation as functions from the fields of the
    actual instance. The coercion registry identifies the function projection. -/
private def checkedFunctionFamily? (witness : Expr) : MetaM (Option CheckedFunctionFamily) := do
  let env ← getEnv
  let ty ← Meta.withTransparency .reducible (Meta.whnf (← Meta.inferType witness))
  let .const cls levels := ty.getAppFn | return none
  unless Lean.isClass env cls do return none
  let some shape := Lean.getStructureInfo? env cls | return none
  unless shape.parentInfo.isEmpty && shape.fieldNames.size == 2 do return none
  let params := ty.getAppArgs.push witness
  let projections := (Array.range shape.fieldNames.size).filterMap fun i => shape.getProjFn? i
  let registered ← projections.filterM fun n => do
    let info ← Meta.getCoeFnInfo? n
    return info.any fun cast => cast.type == .coeFun && cast.numArgs == params.size + 1
      && cast.coercee == params.size
  let #[coercion] := registered | return none
  let function := mkAppN (mkConst coercion levels) params
  let ty ← Meta.inferType function
  Meta.forallBoundedTelescope ty (some 1) fun objects fnType => do
    let #[object] := objects | return none
    let carrier ← Meta.inferType object
    unless carrier.isFVar do return none
    Meta.forallTelescope fnType fun inputs codomain => do
      let #[input] := inputs | return none
      let domain ← Meta.inferType input
      let codomain ← Meta.whnf codomain
      if codomain.containsFVar input.fvarId! || domain.containsFVar object.fvarId!
          || codomain.containsFVar object.fvarId! then return none
      let injective ← Meta.mkAppM ``Function.Injective #[function]
      for field in projections do
        if field == coercion then continue
        let law ← Meta.inferType (mkAppN (mkConst field levels) params)
        if ← Meta.withNewMCtxDepth <| Meta.withTransparency .all <| Meta.isDefEq law injective then
          return some ⟨witness, carrier, domain, codomain, function, coercion, field⟩
      return none

/-- A documented role can refine a family when the actual property instance
    has one proof field about every member and uses that family's coercion. -/
private def checkedFamilyProperty? (witness : Expr) (families : Array CheckedFunctionFamily) : MetaM (Option Json) := do
  let ty ← Meta.inferType witness
  let some name := ty.getAppFn.constName? | return none
  unless ← Meta.isProp ty do return none
  let .const cls levels := ty.getAppFn | return none
  let env ← getEnv
  unless Lean.isClass env cls do return none
  let some shape := Lean.getStructureInfo? env cls | return none
  unless shape.parentInfo.isEmpty && shape.fieldNames.size == 1 do return none
  let some field := shape.getProjFn? 0 | return none
  let args := ty.getAppArgs
  let law ← Meta.inferType (mkAppN (mkConst field levels) (args.push witness))
  Meta.forallBoundedTelescope law (some 1) fun members body => do
    let #[member] := members | return none
    let carrier ← Meta.inferType member
    let #[family] := families.filter (fun f => f.carrier == carrier && args.contains f.witness)
      | return none
    let expected := mkApp family.function member
    let containsApplication ← IO.mkRef false
    Meta.forEachExpr body fun term => do
      if term.getAppFn == expected.getAppFn &&
          term.getAppArgs.extract 0 expected.getAppNumArgs == expected.getAppArgs then
        containsApplication.set true
    unless ← containsApplication.get do return none
    return some <| Json.mkObj [
      ("family", toJson family.witness.fvarId!.name.toString),
      ("declaration", toJson name.toString), ("field", toJson field.toString),
      ("carrierArgument", toJson (args.toList.idxOf carrier)), ("law", toJson (← formula law))]

private def statementBinders (xs : Array Expr) (body : Expr) (structureDocs : Bool) : MetaM (Array Json) := do
  let instances ← xs.filterM fun x => do return !(← x.fvarId!.getDecl).binderInfo.isExplicit
  let families ← instances.filterMapM fun x =>
    try checkedFunctionFamily? x catch _ => pure none
  let binders ← xs.mapM fun x => do
    let binder ← mathBinder (← x.fvarId!.getDecl) structureDocs
    if let some family := families.find? (·.witness == x) then
      return binder.setObjVal! "functionFamily" (Json.mkObj [
        ("carrier", toJson family.carrier.fvarId!.name.toString),
        ("domain", toJson (← formula family.domain)), ("codomain", toJson (← formula family.codomain)),
        ("coercion", toJson family.coercion.toString), ("injectivity", toJson family.injectivity.toString)])
    unless !families.isEmpty && instances.contains x do return binder
    let property ← try checkedFamilyProperty? x families catch _ => pure none
    if let some result := property then return binder.setObjVal! "familyProperty" result
    let type ← Meta.inferType x
    let args := type.getAppArgs
    let some name := type.getAppFn.constName? | return binder
    unless Lean.isClass (← getEnv) name && (← Meta.isProp type) do return binder
    let #[family] := families.filter (fun f => args.contains f.witness && args.contains f.carrier) | return binder
    return binder.setObjVal! "familyRole" (Json.mkObj [
      ("family", toJson family.witness.fvarId!.name.toString),
      ("declaration", toJson name.toString),
      ("carrierArgument", toJson (args.toList.idxOf family.carrier))])
  unless structureDocs do return binders
  let instances ← xs.filterM fun x => do return (← x.fvarId!.getDecl).binderInfo.isInstImplicit
  if instances.isEmpty then return binders
  let symbols ← IO.mkRef ({} : Std.HashMap FVarId (Array Json))
  let mut expressions := #[body]
  for x in xs do expressions := expressions.push (← Meta.inferType x)
  for expr in expressions do
    Meta.forEachExpr expr fun term => do
      let found ← try projectionSymbol? instances term catch _ => pure none
      if let some (owner, symbol) := found then
        symbols.modify (·.alter owner fun prior => some ((prior.getD #[]).push symbol))
  let symbols ← symbols.get
  binders.mapIdxM fun i binder => do
    let some records := symbols[xs[i]!.fvarId!]? | return binder
    return binder.setObjVal! "projectionSymbols" (Json.arr records)

def symbolGoals (ctx : ContextInfo) (mctx : MetavarContext) (ids : List MVarId)
    (notations : IO.Ref NotationIndex) : IO (Array Json) :=
  { ctx with mctx }.runMetaM {} <| captureNotation notations do
    ids.toArray.mapM fun (id : MVarId) => id.withContext do
      let mut locals := #[]
      let mut binders := #[]
      for d in ← getLCtx do
        unless d.isImplementationDetail do
          binders := binders.push (← mathBinder d)
          let v := (← Meta.ppExpr (mkFVar d.fvarId)).pretty
          let ty ← formula (← instantiateMVars d.type)
          let val ← match d.value? with
            | some e => pure (" := " ++ (← Meta.ppExpr (← instantiateMVars e)).pretty)
            | none => pure ""
          locals := locals.push (v ++ " : " ++ ty ++ val)
      return Json.mkObj [("id", toJson id.name.toString), ("context", toJson locals), ("binders", Json.arr binders),
        ("target", toJson (← formula (← instantiateMVars (← id.getType))))]

def symbolReasons (t : TacticInfo) (ctx : ContextInfo) (span : Span) (anchors : Anchors) :
    IO (Array (Bool × String)) := do
  let mut reasons := #[]
  let cited := fun n => (anchors.getD n #[]).any fun s =>
    span.startByte <= s.startByte && s.endByte <= span.endByte
  for g in t.goalsBefore do
    if let some value := t.mctxAfter.eAssignment.find? g then
      let found ← { ctx with mctx := t.mctxAfter }.runMetaM (t.mctxBefore.decls.find! g).lctx do
        let mut names := #[]
        for n in value.getUsedConstants.qsort Name.lt do
          if cited n then
            if let some ci := (← getEnv).find? n then
              if ← Meta.isProp ci.type then names := names.push (false, n.toString)
        for id in (collectFVars {} value).fvarIds do
          if cited id.name then
            if let some d := (← getLCtx).find? id then
              if ← Meta.isProp d.type then names := names.push (true, (← Meta.ppExpr (mkFVar id)).pretty)
        return names
      reasons := reasons ++ found
  return reasons

-- Compare elaborated expressions inside one application, before pretty printing.
def relationEnds? (p : Expr) : Option (Name × Expr × Expr) := do
  let .app (.app head x) y := p.consumeMData | none
  let some rel := head.getAppFn.constName? | none
  guard ([`Eq, `LE.le, `LT.lt, `Iff].contains rel)
  return (rel, x, y)

def limitParts? (p : Expr) : Option (Expr × Expr × Expr) := do
  let .app (.app (.app head f) src) dst := p.consumeMData | none
  guard (head.getAppFn.isConstOf `Filter.Tendsto)
  return (f, src, dst)

def applicationMethod? (e : Expr) : MetaM (Option Json) := do
  let e := e.consumeMData
  if e.hasMVar || e.hasLooseBVars then return none
  if let .fvar id := e then
    let ty ← Meta.inferType e
    if ← Meta.isProp ty then
      return some <| Json.mkObj [("kind", "deduction"), ("method", "assumption"),
        ("binding", toJson id.name.toString), ("formula", toJson (← formula ty)), ("premises", Json.arr #[])]
  if !e.isApp then return none
  let target ← Meta.inferType e
  if !(← Meta.isProp target) then return none
  let rel := relationEnds? target
  let lim := limitParts? target
  let head := e.getAppFn
  let args := e.getAppArgs
  if (head.isConstOf `Exists.intro || head.isConstOf `And.intro) && args.size == 4 then
    let existsIntro := head.isConstOf `Exists.intro
    let proofs := if existsIntro then #[args[3]!] else #[args[2]!, args[3]!]
    let mut sources := #[]
    let mut premises := #[]
    for p in proofs do
      let proof := p.consumeMData
      let prop ← formula (← Meta.inferType proof)
      premises := premises.push prop
      sources := sources.push <| Json.mkObj [("formula", toJson prop),
        ("binding", toJson (if proof.isFVar then some proof.fvarId!.name.toString else none)),
        ("name", toJson (proof.getAppFn.constName?.map Name.toString))]
    let mut fields := [("kind", toJson "deduction"),
      ("method", toJson (if existsIntro then "witness" else "conjunction_introduction")),
      ("formula", toJson (← formula target)), ("premises", toJson premises), ("sources", Json.arr sources)]
    if existsIntro then
      fields := ("witness", Json.mkObj [("value", toJson (← formula args[2]!)),
        ("type", toJson (← formula args[0]!))]) :: fields
    return some (Json.mkObj fields)
  let primitive := if head.isConstOf `Eq.refl || head.isConstOf `rfl then "reflexivity" else
    if head.isConstOf `Or.inl || head.isConstOf `Or.inr then "disjunction_introduction" else ""
  if rel.isNone && lim.isNone && primitive.isEmpty then return none
  let mut ps := #[]
  for arg in e.getAppArgs do
    if ← Meta.isProof arg then ps := ps.push (← Meta.inferType arg)
  let edges := ps.filterMap relationEnds?
  let mut method := primitive
  if let some (r, a, c) := rel then
    for (s, x, y) in edges do
      for (t, u, v) in edges do
        if ps.size == 2 && a == x && y == u && v == c && a != y && c != y &&
            (ps.all fun p => p.getAppFn != target.getAppFn ||
              p.appFn!.appFn! == target.appFn!.appFn!) &&
            (r == s && s == t || [`LE.le, `LT.lt].contains r &&
              [`Eq, `LE.le, `LT.lt].contains s && [`Eq, `LE.le, `LT.lt].contains t &&
              (r != `LT.lt || s == `LT.lt || t == `LT.lt)) then
          method := "transitivity"
  if let some (f, src, dst) := lim then
    let limits := ps.filterMap limitParts?
    for (g, l, a) in limits do
      for (h, k, b) in limits do
        if l == src && k == src && a == dst && b == dst && f != g && f != h &&
            edges.contains (`LE.le, g, f) && edges.contains (`LE.le, f, h) then
          method := "squeeze"
  if method.isEmpty then return none
  return some <| Json.mkObj [("kind", "deduction"), ("method", toJson method),
    ("formula", toJson (← formula target)), ("premises", toJson (← ps.mapM formula)),
    ("name", toJson (e.getAppFn.constName?.map Name.toString))]

def mathEvidence (t : TacticInfo) (ctx : ContextInfo) (span : Span) (anchors : Anchors)
    (token : String) (notations : IO.Ref NotationIndex) : IO (Array Json) := do
  let [g] := t.goalsBefore | return #[]
  let prior := (t.mctxBefore.decls.find! g).lctx
  let mut facts := #[]
  if let some assignment := t.mctxAfter.eAssignment.find? g then
    facts ← { ctx with mctx := t.mctxAfter }.runMetaM prior <| captureNotation notations do
      let mut found := #[]
      let expr ← instantiateMVars assignment
      let target ← instantiateMVars (t.mctxBefore.decls.find! g).type
      if !expr.hasMVar && !target.hasMVar then
        let mut hypotheses := #[]
        for id in (collectFVars {} expr).fvarIds do
          if let some d := prior.find? id then
            if !d.isImplementationDetail && (← Meta.isProp d.type) then
              hypotheses := hypotheses.push id.name.toString
        let relation := match relationEnds? target with
          | some (r, _, _) => toJson r.toString
          | none => Json.null
        found := found.push <| Json.mkObj [("kind", "proved"), ("formula", toJson (← formula target)),
          ("hypotheses", toJson hypotheses), ("relation", relation)]
        if let some deduction ← applicationMethod? expr then found := found.push deduction
      -- Only source-mentioned applications with all arguments instantiated.
      -- Do not descend through unopened binders or assign their locals to this scope.
      let mut stack := #[expr]
      let mut seen : Std.HashSet Expr := {}
      let simp := ["simp", "simp!", "simp?", "simp_all", "simpa", "simpa?", "dsimp", "dsimp!", "simp_rw"].contains token
      let env ← getEnv
      while let some e := stack.back? do
        stack := stack.pop
        if seen.contains e then continue
        seen := seen.insert e
        unless e.isApp do continue
        let head := e.getAppFn
        if let .const n _ := head then
          let mentioned := (anchors.getD n #[]).any
            (fun s => span.startByte <= s.startByte && s.endByte <= span.endByte)
          let support := simp && (env.find? n).any ConstantInfo.isTheorem
          if !e.hasMVar && !e.hasLooseBVars && (mentioned || support) then
            let ty ← Meta.inferType e
            let rewrite := ty.getAppFn.isConstOf ``Eq || ty.getAppFn.isConstOf ``Iff
            let wrapper := [`Eq.refl, `Eq.trans, `Eq.symm, `congrArg, `congr].contains n
            if (← Meta.isProp ty) && !ty.isForall && (mentioned || (rewrite && !wrapper)) then
              let mut premises := #[]
              let mut signature ← Meta.inferType head
              for a in e.getAppArgs do
                if let .forallE _ domain body binder := ← Meta.whnf signature then
                  if !binder.isInstImplicit && (← Meta.isProp domain) then
                    premises := premises.push (← formula (← Meta.inferType a))
                  signature := body.instantiate1 a
              found := found.push <| Json.mkObj [("kind", "cited"), ("name", toJson n.toString),
                ("formula", toJson (← formula ty)), ("premises", toJson premises)]
        stack := stack ++ e.getAppArgs
      return found
  if let [child] := t.goalsAfter then
    let next := (t.mctxAfter.decls.find! child).lctx
    let fresh := next.decls.toArray.filterMap id |>.filter (fun d =>
      !(prior.find? d.fvarId).isSome && !d.isImplementationDetail)
    if let #[v, h] := fresh then
      let choices ← {ctx with mctx := t.mctxAfter}.runMetaM next <| captureNotation notations do
        let mut found := #[]
        for d in prior do
          if (next.find? d.fvarId).isSome || d.type.hasMVar then continue
          let ex ← Meta.whnf d.type
          if ex.isAppOfArity ``Exists 2 then
            let args := ex.getAppArgs
            if (← Meta.isDefEq args[0]! v.type) && (← Meta.isDefEq (mkApp args[1]! (mkFVar v.fvarId)) h.type) then
              found := found.push <| Json.mkObj [("kind", "witness"), ("from", toJson d.fvarId.name.toString),
                ("variable", ← mathBinder v), ("property", ← mathBinder h)]
        return found
      facts := facts ++ choices
  return facts

partial def branchEntries (tree : InfoTree) (ctx? : Option ContextInfo) (parents : List MVarId)
    (notations : IO.Ref NotationIndex) :
    IO (Array Json) := do
  match tree with
  | .hole _ => return #[]
  | .context c child => branchEntries child (c.mergeIntoOuter? ctx?) parents notations
  | .node info children =>
    if let some ctx := ctx? then
      if let .ofTacticInfo t := info then
        let fresh := t.goalsBefore.filter (!parents.contains ·)
        unless fresh.isEmpty do return ← symbolGoals ctx t.mctxBefore fresh notations
    let mut entries := #[]
    for child in children do
      entries := entries ++ (← branchEntries child (info.updateContext? ctx?) parents notations)
    return entries

partial def symbolSteps (tree : InfoTree) (ctx? : Option ContextInfo) (events : IO.Ref (Array Json))
    (anchors : Anchors) (notations : IO.Ref NotationIndex) : IO Unit := do
  match tree with
  | .hole _ => pure ()
  | .context c child => symbolSteps child (c.mergeIntoOuter? ctx?) events anchors notations
  | .node info children =>
    if let some ctx := ctx? then
      if let .ofTacticInfo t := info then
        if let some span := spanOf ctx.fileMap t.stx then
          unless t.goalsBefore.isEmpty || t.stx.isAtom || t.stx.getKind == `Lean.Parser.Term.byTactic do
            let before ← symbolGoals ctx t.mctxBefore t.goalsBefore notations
            let after ← symbolGoals ctx t.mctxAfter t.goalsAfter notations
            let reasons ← symbolReasons t ctx span anchors
            let token := (t.stx.getArgs[0]?.map Syntax.getAtomVal).getD ""
            let facts ← mathEvidence t ctx span anchors token notations
            let mut branches := #[]
            if ["induction", "cases", "by_cases", "by_cases!", "rcases", "split_ifs"].contains token &&
                t.goalsAfter.isEmpty then
              for child in children do
                branches := branches ++ (← branchEntries child (info.updateContext? ctx?) t.goalsBefore notations)
            events.modify fun es => es.push (Json.mkObj [
              ("span", toJson span), ("before", Json.arr before), ("after", Json.arr after),
              ("using", toJson reasons), ("facts", Json.arr facts),
              ("syntaxKind", toJson t.stx.getKind.toString),
              ("branchGoals", Json.arr branches), ("token", toJson token)])
    for child in children do symbolSteps child (info.updateContext? ctx?) events anchors notations

private def binderArity : Expr → Nat
  | .forallE _ _ body _ => binderArity body + 1
  | .mdata _ body => binderArity body
  | _ => 0

private def swapsArguments (left right : Expr) : MetaM Bool := do
  Meta.lambdaTelescope left fun xs l => Meta.lambdaTelescope right fun ys r => do
    let l := l.consumeMData
    let r := r.consumeMData
    let args := l.getAppArgs
    if xs.size != 1 || ys.size != 1 || args.size != 3 || args[2]! != xs[0]! then
      return false
    if !l.getAppFn.isFVar || args[0]! == args[1]! then return false
    let conclusion ← Meta.inferType l
    if conclusion.getAppArgs != #[args[0]!, args[1]!] then return false
    for arg in r.getAppArgs do
      let arg := arg.consumeMData
      if arg.getAppFn == l.getAppFn && arg.getAppArgs == #[args[1]!, args[0]!, ys[0]!] then
        let premise ← Meta.inferType arg
        if premise.getAppFn == conclusion.getAppFn && premise.getAppArgs == #[args[1]!, args[0]!] then
          return true
    return false

private def isEliminationRule (env : Environment) (info : ConstantInfo) : MetaM Bool := do
  if let .recInfo _ := info then return true
  if let .quotInfo q := info then return q.kind matches .ind
  if Lean.isAuxRecursor env info.name then return true
  return (← Meta.getMatcherInfo? info.name).isSome

private partial def forallBody (type : Expr) : Expr :=
  if type.isForall then forallBody type.bindingBody! else type.consumeMData

/-- Find the original proof argument of a constructorless recursor, also through a
    definition that forwards one of its binders to the kernel recursor. -/
private def emptyEliminationMajor? (info : ConstantInfo) (args : Array Expr) : MetaM (Option Nat) := do
  let major ← match info with
    | .recInfo recursor =>
      pure <| if recursor.rules.isEmpty then some recursor.getMajorIdx else none
    | .defnInfo definition =>
      Meta.lambdaTelescope definition.value fun binders body => do
        let some name := body.getAppFn.constName? | return none
        let .recInfo recursor ← getConstInfo name | return none
        unless recursor.rules.isEmpty do return none
        let some subject := body.getAppArgs[recursor.getMajorIdx]? | return none
        return binders.findIdx? (· == subject)
    | _ => pure none
  let some pos := major | return none
  let some subject := args[pos]? | return none
  unless ← Meta.isProof subject do return none
  return some pos

private def representativeConstructor? (motive branch : Expr) : MetaM (Option Name) := do
  Meta.forallTelescope (← Meta.inferType branch) fun locals goal => do
    let #[value] := goal.getAppArgs | return none
    unless goal.getAppFn == motive do return none
    let built ← Meta.withTransparency .all (Meta.whnf value)
    if let some ctor ← Meta.isConstructorApp? built then return some ctor.name
    unless built.getAppArgs.any (locals.contains ·) do return none
    let .const name _ := built.getAppFn | return none
    match ← getConstInfo name with
    | .quotInfo q => return if q.kind matches .ctor then some name else none
    | _ => return none

private def coversRepresentatives (motive : Expr) (branches : Array Expr) : MetaM Bool := do
  let mut constructors := #[]
  for branch in branches do
    let some name ← representativeConstructor? motive branch | return false
    constructors := constructors.push name
  let some first := constructors[0]? | return false
  match ← getConstInfo first with
  | .quotInfo _ => return constructors.size == 1
  | .ctorInfo ctor =>
    let .inductInfo family ← getConstInfo ctor.induct | return false
    return constructors.size == family.ctors.length && family.ctors.all (constructors.contains ·)
  | _ => return false

private def distinctConstructors? (equality : Expr) : MetaM Bool := do
  unless equality.isAppOfArity ``Eq 3 do return false
  let #[_, left, right] := equality.getAppArgs | return false
  let some first ← Meta.isConstructorApp'? left | return false
  let some second ← Meta.isConstructorApp'? right | return false
  return first.induct == second.induct && first.cidx != second.cidx

/-- Recognize the checked type of transport from a reflexivity case along an equality. -/
private def transportShape? (head signature : Expr) (args : Array Expr) : MetaM (Option Json) := do
  let body := forallBody signature
  unless body.getAppFn.isBVar && (body.getAppNumArgs == 1 || body.getAppNumArgs == 2) do return none
  Meta.forallTelescope signature fun params result => do
    unless args.size >= params.size do return none
    let predicate := result.getAppFn
    let some predicatePos := params.findIdx? (· == predicate) | return none
    unless forallBody (← Meta.inferType args[predicatePos]!) == .sort .zero do return none
    let indices := result.getAppArgs
    let target := indices[0]!
    unless params.contains target do return none
    for equalityPos in [:params.size] do
      let equality := params[equalityPos]!
      let ty ← Meta.inferType equality
      unless ty.isAppOfArity ``Eq 3 do continue
      let #[_, left, right] := ty.getAppArgs | continue
      unless (right == target && left != target) || (left == target && right != target) do continue
      let source := if right == target then left else right
      if indices.size == 2 && indices[1]! != equality then continue
      let base ← if indices.size == 1 then pure (mkApp predicate source)
        else do pure (mkApp2 predicate source (← Meta.mkEqRefl source))
      for minorPos in [:params.size] do
        let minorType ← Meta.inferType params[minorPos]!
        if minorType.getAppFn == predicate && (← Meta.isDefEq minorType base) then
          let transported ← Meta.inferType (mkAppN head (args.extract 0 params.size))
          return some <| Json.mkObj [("equality", toJson equalityPos), ("minor", toJson minorPos),
            ("arity", toJson params.size), ("conclusion", toJson (← formula transported))]
    return none

/-- Recover a single-predicate elimination, including induction with proof indices.
    The predicate and the recursive hypotheses are identified by binder identity. -/
private def eliminationShape? (info : ConstantInfo) (args : Array Expr) : MetaM (Option Json) := do
  let body := forallBody info.type
  let indices := body.getAppNumArgs
  unless body.getAppFn.isBVar && indices > 0 do return none
  Meta.forallTelescope info.type fun params conclusion => do
    let motive := conclusion.getAppFn
    let motiveArgs := conclusion.getAppArgs
    let subject := motiveArgs.back!
    let some motivePos := params.findIdx? (· == motive) | return none
    let some major := params.findIdx? (· == subject) | return none
    let some predicate := args[motivePos]? | return none
    unless forallBody (← Meta.inferType predicate) == .sort .zero do return none
    if indices > 1 then
      unless ← Meta.isProof subject do return none
    let partialApp := args.size + 1 == params.size && major == args.size
    unless args.size >= params.size || partialApp do return none
    let mut minors := #[]
    let mut hasRecursive := false
    let mut hasBase := false
    for i in [:min args.size params.size] do
      if i != motivePos && i != major then
        let ty ← Meta.inferType params[i]!
        let minor ← Meta.forallTelescope ty fun locals result => do
          if result.getAppFn != motive || result.getAppNumArgs != indices then return none
          let recursive ← locals.anyM fun x => do
            let goal := forallBody (← Meta.inferType x)
            return goal.getAppFn == motive && goal.getAppNumArgs == indices
          return some recursive
        if let some recursive := minor then
          minors := minors.push i
          hasRecursive := hasRecursive || recursive
          hasBase := hasBase || !recursive
    if minors.isEmpty then return none
    if indices > 1 && !(hasRecursive && hasBase) then return none
    let genuine ← isEliminationRule (← getEnv) info
    if !genuine && !(hasRecursive && hasBase) then
      unless ← coversRepresentatives motive (minors.map fun i => params[i]!) do return none
    let rule := if hasRecursive then "induction" else if minors.size == 1 then "decomposition" else "cases"
    let mut fields := [("rule", toJson rule), ("major", toJson major),
      ("minors", toJson minors), ("partial", toJson partialApp)]
    if indices > 1 then
      if let some data := params.findIdx? (· == motiveArgs[0]!) then
        fields := ("subjectIndex", toJson data) :: fields
    return some <| Json.mkObj fields

private def conjunctionElimination? (name : Name) (args : Array Expr) (target : Expr) :
    MetaM (Option (Nat × Nat)) := do
  let slots ← if name == ``And.casesOn && args.size == 5 then
      pure (some (3, 4))
    else do
      let some info ← Meta.getMatcherInfo? name | pure none
      if info.numDiscrs == 1 && info.numAlts == 1 && info.arity == args.size then
        pure (some (info.getFirstDiscrPos, info.getFirstAltPos))
      else
        pure none
  let some (major, minor) := slots | return none
  let conjunction ← Meta.whnf (← Meta.inferType args[major]!)
  if !conjunction.isAppOfArity ``And 2 then return none
  Meta.lambdaTelescope args[minor]! fun xs body => do
    let #[left, right] := xs | return none
    let parts := conjunction.getAppArgs
    if ← Meta.isDefEq (← Meta.inferType left) parts[0]! then
      if ← Meta.isDefEq (← Meta.inferType right) parts[1]! then
        if ← Meta.isDefEq (← Meta.inferType body) target then
          return some (major, minor)
    return none

private structure DataScope where
  binders : Array Expr
  printConclusion : Expr → MetaM String

/-- Abstract the enclosing data binders used by the proof and its required
    type, following dependencies in binder types and local definitions. -/
private def scopedDataProof? (scope : DataScope) (proof target : Expr) : MetaM (Option Json) := do
  let mut refs := Lean.collectFVars (Lean.collectFVars {} proof) target
  let mut used := #[]
  for binder in scope.binders.reverse do
    let id := binder.fvarId!
    if refs.fvarIds.contains id then
      let decl ← id.getDecl
      refs := Lean.collectFVars refs decl.type
      if let some value := decl.value? then refs := Lean.collectFVars refs value
      used := used.push binder
  if used.isEmpty then return none
  used := used.reverse
  let abstracted ← Meta.mkLambdaFVars used proof
  let conclusion ← Meta.mkForallFVars used target
  Meta.check abstracted
  unless ← Meta.withTransparency .all (Meta.isDefEq (← Meta.inferType abstracted) conclusion) do
    throwError "abstracted data proof does not establish its scoped conclusion"
  return some <| Json.mkObj [
    ("bindings", toJson (used.map fun binder => binder.fvarId!.name.toString)),
    ("conclusion", toJson (← scope.printConclusion conclusion))]

/-- Recognize a checked projection or a theorem whose body forwards directly
    to one, keeping the actual structure argument. -/
private def forwardedProofField? (term : Expr) : MetaM (Option (Name × Expr)) := do
  let .const name levels := term.getAppFn | return none
  let env ← getEnv
  let args := term.getAppArgs
  let applied ← if (env.getProjectionFnInfo? name).isSome then pure term else do
    let some (.thmInfo info) := env.find? name | return none
    pure (mkAppN (info.value.instantiateLevelParams info.levelParams levels) args).headBeta
  unless applied.getAppArgs.all (fun a => args.any (·.consumeMData == a.consumeMData)) do return none
  match applied.getAppFn.consumeMData with
  | .proj structureName index value =>
    let some field := (Lean.getStructureInfo? env structureName).bind (·.getProjFn? index) | return none
    return some (field, value.consumeMData)
  | .const field _ =>
    let some projection := env.getProjectionFnInfo? field | return none
    let some value := applied.getAppArgs[projection.numParams]? | return none
    return some (field, value.consumeMData)
  | _ => return none

/-- Retain the receiver of a proof projection. Its name alone does not
    determine which construction supplied this particular proof. -/
private def constructionUse? (field : Name) (owner : Expr) : MetaM (Option Json) := do
  let some name := owner.getAppFn.constName? | return none
  let env ← getEnv
  if (env.getModuleIdxFor? name).isSome then return none
  let some (.defnInfo _) := env.find? name | return none
  let some proj := env.getProjectionFnInfo? field | return none
  return some <| Json.mkObj [("object", toJson name.toString), ("projection", toJson field.toString),
    ("position", toJson proj.i), ("application", toJson (← formula owner))]

/-- Record how two checked pointwise equality propositions agree, side by side. -/
private partial def pointwiseConversion? (proof expected : Expr) (binders : Array String := #[]) :
    MetaM (Option Json) := do
  if let .lam n actualDomain body bi := proof.consumeMData then
      let .forallE _ domain rest _ := expected.consumeMData | return none
      if ← Meta.isProp domain then return none
      unless ← Meta.withTransparency .all (Meta.isDefEq actualDomain domain) do return none
      let name := (← getLCtx).getUnusedName n.eraseMacroScopes
      return ← Meta.withLocalDecl name bi actualDomain fun x =>
        pointwiseConversion? (body.instantiate1 x) (rest.instantiate1 x) (binders.push name.toString)
  if binders.isEmpty then return none
  let actual ← Meta.inferType proof
  unless actual.getAppFn.isConstOf ``Eq && expected.getAppFn.isConstOf ``Eq do return none
  let #[_, a, b] := actual.getAppArgs | return none
  let #[_, c, d] := expected.getAppArgs | return none
  let same := fun x y => Meta.withNewMCtxDepth <| Meta.withTransparency .all <| Meta.isDefEq x y
  unless (← same a c) && (← same b d) do return none
  let left ← #[c, a].mapM formula
  let right ← #[d, b].mapM formula
  return some <| Json.mkObj [("binders", toJson binders), ("left", toJson left), ("right", toJson right)]

private def universeData : Level → Json
  | .zero => toJson "zero"
  | .succ u => Json.mkObj [("succ", universeData u)]
  | .max u v => Json.mkObj [("max", Json.arr #[universeData u, universeData v])]
  | .imax u v => Json.mkObj [("imax", Json.arr #[universeData u, universeData v])]
  | .param n => Json.mkObj [("param", toJson n.toString)]
  | .mvar id => Json.mkObj [("mvar", toJson id.name.toString)]

private def binderMode : BinderInfo → String
  | .default => "explicit"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instance"

private structure ProofInventory where
  signatures : Std.HashMap Name String := {}
  -- Keys include all arguments, including implicit instances and local fvar identities.
  firstUse : Std.HashMap Expr String := {}
  -- Equal printed formulas can refer to different locals. Intern only by Expr.
  resultIds : Std.HashMap Expr Nat := {}
  results : Array Json := #[]

mutual

/-- Both ends of a checked conversion get their own expression root. -/
private partial def resultView (type : Expr) (nodes : IO.Ref (Array Json))
    (declarations : IO.Ref ProofInventory) : MetaM Nat := do
  match (← declarations.get).resultIds[type]? with
    | some key => pure key
    | none => do
      let views ← IO.mkRef #[]
      graphData type "display/result" nodes views declarations
      let key := (← declarations.get).results.size
      let result := Json.arr (← views.get)
      declarations.modify fun inv => { inv with
        results := inv.results.push result
        resultIds := inv.resultIds.insert type key }
      pure key

/-- Occurrences are paths in the checked term. Proof arguments are selected from
    the instantiated binder domains, independently of any recognized tactic. -/
partial def graphTerm (term : Expr) (path : String) (nodes : IO.Ref (Array Json))
    (dataNodes : IO.Ref (Array Json)) (declarations : IO.Ref ProofInventory) : MetaM Unit := do
  let e := term.consumeMData
  let type ← Meta.inferType e
  let target ← formula type
  let resultId ← resultView type nodes declarations
  let emit := fun (fields : List (String × Json)) =>
    nodes.modify (·.push (Json.mkObj ([("id", toJson path), ("result", toJson target),
      ("resultExpression", toJson resultId)] ++ fields)))
  match e with
  | .lam n dom body bi =>
    let domain := path ++ "/domain/data"
    graphData dom domain nodes dataNodes declarations
    let name := (← getLCtx).getUnusedName n.eraseMacroScopes
    Meta.withLocalDecl name bi dom fun x => do
      emit [("kind", "lambda"), ("binder", ← mathBinder (← x.fvarId!.getDecl)), ("dataDomain", toJson domain)]
      graphTerm (body.instantiate1 x) (path ++ "/body") nodes dataNodes declarations
  | .letE n dom val body _ =>
    let proofValue ← Meta.isProp dom
    let domain := path ++ "/domain/data"
    let value := path ++ "/value/data"
    graphData dom domain nodes dataNodes declarations
    if proofValue then graphTerm val (path ++ "/value") nodes dataNodes declarations
    else graphData val value nodes dataNodes declarations
    let name := (← getLCtx).getUnusedName n.eraseMacroScopes
    Meta.withLetDecl name dom val fun x => do
      let fields : List (String × Json) := [("kind", "let"), ("binder", ← mathBinder (← x.fvarId!.getDecl)),
        ("proofValue", toJson proofValue), ("dataDomain", toJson domain)]
      emit (if proofValue then fields else fields ++ [("dataValue", toJson value)])
      graphTerm (body.instantiate1 x) (path ++ "/body") nodes dataNodes declarations
  | .proj s i owner =>
    let hasSource ← Meta.isProof owner
    let fields : List (String × Json) := [("kind", "projection"), ("structure", toJson s.toString), ("field", toJson i),
      ("proofOwner", toJson hasSource), ("owner", toJson (← formula owner))]
    if hasSource then
      emit fields
      graphTerm owner (path ++ "/owner") nodes dataNodes declarations
    else
      let source := path ++ "/owner/data"
      graphData owner source nodes dataNodes declarations
      let field := (Lean.getStructureInfo? (← getEnv) s).bind (·.getProjFn? i)
      let use ← match field with
        | some name => constructionUse? name owner
        | none => pure none
      let fields := if let some use := use then ("constructionUse", use) :: fields else fields
      emit (fields ++ [("dataOwner", toJson source)])
  | _ =>
    let head := e.getAppFn.consumeMData
    let args := e.getAppArgs
    let mut fields := [("kind", toJson "application")]
    if let .const n _ := head then
      let info ← getConstInfo n
      if !(← declarations.get).signatures.contains n then
        let signature ← formula info.type
        declarations.modify fun inventory =>
          {inventory with signatures := inventory.signatures.insert n signature}
      let arity := binderArity info.type
      fields := ("callee", toJson n.toString) :: ("calleeArity", toJson arity) :: fields
      if info.isTheorem then
        fields := ("theoremTypeHash", toJson (toString (hash info.type))) :: fields
      if args.size > arity then
        let intermediate ← Meta.inferType (mkAppN head (args.extract 0 arity))
        if ← Meta.isProp intermediate then
          fields := ("prefixConclusion", toJson (← formula intermediate)) :: fields
      if let some (major, minor) ← conjunctionElimination? n args type then
        fields := ("conjunctionElimination", Json.mkObj [
          ("major", toJson major), ("minor", toJson minor)]) :: fields
      if let some shape ← eliminationShape? info args then
        fields := ("elimination", shape) :: fields
      if let some major ← emptyEliminationMajor? info args then
        fields := ("emptyElimination", toJson major) :: fields
      if let some transport ← transportShape? head info.type args then
        fields := ("transport", transport) :: fields
      if let .recInfo recursor := info then
        if recursor.all.length > 1 && recursor.numMotives > 1 then
          fields := ("mutualTypes", toJson (recursor.all.map Name.toString)) :: fields
      if n == ``Classical.byContradiction then
        if (← Meta.whnf (← Meta.inferType e)).getAppFn.isConstOf ``Exists then
          fields := ("existenceByContradiction", toJson true) :: fields
      if n == ``Or.elim && args.size == 6 then
        if ← swapsArguments args[4]! args[5]! then
          fields := ("swappedBranches", toJson true) :: fields
      if n == ``WellFounded.induction && args.size == binderArity info.type &&
          args[1]!.getUsedConstants.contains ``measure then
        fields := ("measureInduction", toJson true) :: fields
    else if let .fvar id := head then
      fields := ("binding", toJson id.name.toString) :: fields
    else if e.isApp && (← Meta.isProof head) then
      fields := ("function", toJson (path ++ "/fn")) :: fields
      graphTerm head (path ++ "/fn") nodes dataNodes declarations
    else
      emit [("kind", "gap"), ("reason", "unsupported proof head"), ("term", toJson (← formula e))]
      return
    let mut signature ← Meta.inferType head
    let mut arguments := #[]
    let mut slots := #[]
    let mut instances := #[]
    let mut contradiction := false
    let yieldsFalse := (← truthValue? type) == some ``False
    let instantiatesProof ← if head.isFVar then Meta.isProof head else pure false
    for arg in args do
      let .forallE n dom body binder ← Meta.whnf signature | throwError "missing application binder at {path}"
      let pos := arguments.size
      let proof ← Meta.isProp dom
      let mut expected ← formula dom
      let actualType ← if proof then Meta.inferType arg else pure dom
      let actual ← if proof then formula actualType else pure expected
      if actual != expected then
        -- Applying a motive and renaming bound variables do not change the
        -- mathematical premise. Keep a separate conversion for other changes.
        let normalized ← Core.betaReduce dom
        expected ← if (← Core.betaReduce actualType) == normalized then pure actual else formula normalized
      let mut data := [("position", toJson pos), ("parameter", toJson n.toString),
        ("type", toJson expected)]
      if binder.isInstImplicit then
        data := ("instance", toJson true) :: data
        instances := instances.push (pos, arg.consumeMData)
      else if !binder.isExplicit && (← Meta.whnf dom).isSort then
        data := ("typeArgument", toJson true) :: data
      if instantiatesProof && !proof && body.hasLooseBVar 0 then
        data := ("instanceOfForall", toJson true) :: data
      if proof then
        if yieldsFalse && !contradiction && !binder.isInstImplicit then
          contradiction ← distinctConstructors? actualType
        slots := slots.push pos
        let source := s!"{path}/{pos}"
        if actual != expected then
          let checked ← Meta.withTransparency .all (Meta.isDefEq actualType dom)
          data := ("defeq", toJson checked) :: data
          if checked then
            let expectedId ← resultView (← Core.betaReduce dom) nodes declarations
            data := ("expectedExpression", toJson expectedId) :: data
            if let some presentation ← try pointwiseConversion? arg dom catch _ => pure none then
              data := ("pointwiseConversion", presentation) :: data
        data := ("source", toJson source) :: ("sourceType", toJson actual) :: data
        graphTerm arg source nodes dataNodes declarations
      else
        let source := s!"{path}/{pos}/data"
        graphData arg source nodes dataNodes declarations (asInstance := binder.isInstImplicit)
        data := ("value", toJson (← formula arg)) :: ("dataSource", toJson source) :: data
      arguments := arguments.push (Json.mkObj data)
      signature := body.instantiate1 arg
    if contradiction then fields := ("constructorContradiction", toJson true) :: fields
    if type.getAppFn.constName?.any (Lean.isClass (← getEnv)) then
      fields := ("classResult", toJson true) :: fields
    else
      let env ← getEnv
      let hasLocalOwner := args.any fun arg =>
        arg.consumeMData.getAppFn.constName?.any fun n => (env.getModuleIdxFor? n).isNone
      let forwarded ← if hasLocalOwner || !instances.isEmpty then forwardedProofField? e else pure none
      if let some (field, value) := forwarded then
        if let some use ← constructionUse? field value then
          fields := ("constructionUse", use) :: fields
        if let #[(owner, _)] := instances.filter (fun (_, arg) => arg == value) then
          fields := ("proofField", Json.mkObj [("field", toJson field.toString), ("owner", toJson owner)]) :: fields
    if head.isConst then
      let first := (← declarations.get).firstUse.getD e path
      if first == path then
        declarations.modify fun inventory =>
          {inventory with firstUse := inventory.firstUse.insert e path}
      let refs := Lean.collectFVars (Lean.collectFVars {} e) type
      fields := ("proofIdentity", toJson first) ::
        ("freeBindings", toJson (refs.fvarIds.map fun id => id.name.toString)) :: fields
    emit (fields ++ [("arguments", Json.arr arguments), ("proofSlots", toJson slots)])

/-- Keep all data dependencies. Additional display trees for inferred conclusions
    and citation types need only explicit arguments. Never follow proofs recursively
    from a proof's own result type back into the dependency graph. -/
partial def graphData (term : Expr) (path : String) (nodes dataNodes : IO.Ref (Array Json))
    (declarations : IO.Ref ProofInventory) (expected : Option Expr := none)
    (scope : Option DataScope := none) (asInstance := false) : MetaM Unit := do
  let e := term.consumeMData
  let emit := fun (fields : List (String × Json)) => do
    dataNodes.modify (·.push (Json.mkObj (("id", toJson path) :: fields)))
  let displayOnly := path.startsWith "display/"
  if ← Meta.isProof e then
    if displayOnly then return ← emit [("kind", "proofArgument")]
    let source := path ++ "/proof"
    let type ← Meta.inferType e
    let proposition ← formula type
    graphTerm e source nodes dataNodes declarations
    let mut fields := [("kind", toJson "proof"), ("source", toJson source), ("type", toJson proposition)]
    let expected ← expected.mapM fun ty => do return ← Core.betaReduce ty
    if let some requirement := expected then
      let required ← formula requirement
      fields := ("expectedType", toJson required) :: fields
      if required != proposition then
        let checked ← Meta.withTransparency .all (Meta.isDefEq type requirement)
        fields := ("defeq", toJson checked) :: fields
        if checked then
          fields := ("expectedExpression", toJson (← resultView requirement nodes declarations)) :: fields
    if let some localScope := scope then
      if let some evidence ← scopedDataProof? localScope e (expected.getD type) then
        fields := ("scope", evidence) :: fields
    return ← emit fields
  let child := fun role expr requirement (instanceChild : Bool) => do
    let source := path ++ "/" ++ role
    graphData expr source nodes dataNodes declarations requirement scope instanceChild
    return (role, toJson source)
  let bodyLink := fun body binder (localScope : DataScope) => do
    let source := path ++ "/body"
    let localScope := { localScope with binders := localScope.binders.push binder }
    graphData (body.instantiate1 binder) source nodes dataNodes declarations none (some localScope)
    return ("body", toJson source)
  let getScope := do
    if let some saved := scope then return saved
    let ctx ← getLCtx
    let instances ← Meta.getLocalInstances
    return { binders := #[], printConclusion := fun type => Meta.withLCtx ctx instances (formula type) }
  let children := fun (kind : String) (links : List (String × Json)) (fields : List (String × Json)) => do
    emit (("kind", toJson kind) :: ("children", Json.mkObj links) :: fields)
  match e with
  | .fvar id =>
    emit [("kind", "binding"), ("binding", toJson id.name.toString)]
  | .lam n domain body bi | .forallE n domain body bi =>
    let domainLink ← child "domain" domain none false
    let name := (← getLCtx).getUnusedName (if n.isAnonymous then `x else n.eraseMacroScopes)
    let localScope ← getScope
    Meta.withLocalDecl name bi domain fun x => do
      let binder ← mathBinder (← x.fvarId!.getDecl)
      let body ← bodyLink body x localScope
      let fields := [("binder", binder), ("mode", toJson (binderMode bi)),
        ("dependent", toJson (e.bindingBody!.hasLooseBVar 0)), ("isProp", toJson (← Meta.isProp e))]
      children (if e.isLambda then "lambda" else "forall") [domainLink, body] fields
  | .letE n domain value body _ =>
    let domainLink ← child "domain" domain none false
    let valueLink ← child "value" value (some domain) false
    let name := (← getLCtx).getUnusedName n.eraseMacroScopes
    let localScope ← getScope
    Meta.withLetDecl name domain value fun x => do
      let binder ← mathBinder (← x.fvarId!.getDecl)
      let body ← bodyLink body x localScope
      children "let" [domainLink, valueLink, body] [("binder", binder)]
  | .app .. =>
    let fn := e.getAppFn
    let asInstance := asInstance && fn.consumeMData.isConst
    let mut signature ← Meta.inferType fn
    let head ← child "fn" fn none false
    let args := e.getAppArgs
    let mut links := #[head]
    let mut instances := #[]
    let mut modes := #[]
    let mut extraProof := false
    for i in [:args.size] do
      let .forallE _ domain rest binder ← Meta.whnf signature | throwError "missing data application binder at {path}"
      let arg := args[i]!
      modes := modes.push (binderMode binder)
      if displayOnly && !binder.isExplicit then
        signature := rest.instantiate1 arg
        continue
      let isInstance := asInstance && binder.isInstImplicit
      let link ← child (toString i) arg (some domain) isInstance
      links := links.push link
      if isInstance then
        instances := instances.push link.1
      else if asInstance && (← Meta.isProp domain) then
        extraProof := true
      signature := rest.instantiate1 arg
    let fields := if !extraProof && !instances.isEmpty then [("instanceChildren", toJson instances)] else []
    let mut fields := fields
    if displayOnly || path.startsWith "statement/" then
      if let some value := e.nat? then
        fields := ("numeral", toJson (toString value)) :: fields
      else if !modes.contains "explicit" && !e.hasLooseBVars then
        -- A nullary notation has no tagged operand spans. Record only a
        -- single glyph, never a delaborated expression as an opaque token.
        let token := (← Meta.ppExpr e).pretty
        if token.length == 1 && !token.toList.head!.isAlphanum then
          fields := ("atom", toJson token) :: fields
      if let some head := fn.constName? then
        if let some cast ← Meta.getCoeFnInfo? head then
          if args.size >= cast.numArgs && cast.type != .coeSort then
            fields := ("coercion", Json.mkObj [("operand", toJson cast.coercee),
              ("arguments", toJson cast.numArgs), ("function", toJson (cast.type == .coeFun))]) :: fields
    children "application" links.toList (("argumentModes", toJson modes) :: fields)
  | .proj structureName index owner =>
    let owner ← child "owner" owner none asInstance
    let fields := if asInstance then [("instanceChildren", toJson #["owner"])] else []
    children "projection" [owner] (("structure", toJson structureName.toString) ::
      ("index", toJson index) :: fields)
  | .const name levels =>
    emit [("kind", "constant"), ("declaration", toJson name.toString),
      ("levels", toJson (levels.map universeData))]
  | .sort level => emit [("kind", "sort"), ("level", universeData level)]
  | .lit (.natVal n) =>
    emit [("kind", "literal"), ("type", "Nat"), ("value", toJson (toString n))]
  | .lit (.strVal s) =>
    emit [("kind", "literal"), ("type", "String"), ("value", toJson s)]
  | _ =>
    emit [("kind", "gap"), ("reason", "unsupported data expression")]

end

private partial def alignLeadingBinders (term statement : Expr) : Expr :=
  match term.consumeMData, statement.consumeMData with
  | .lam _ domain body info, .forallE name _ expected _ =>
    .lam name domain (alignLeadingBinders body expected) info
  | _, _ => term

private def reduceWorker (worker : Expr) (args : Array Expr) : MetaM Expr := do
  let applied := mkAppN worker args
  let body := (← Meta.unfoldDefinition? applied).getD applied
  Meta.transform body (skipConstInApp := true) (pre := fun e => do
    if e.isHeadBetaTarget then
      return .visit e.headBeta
    let isProjection := match e.consumeMData with
      | .proj name _ _ => name == ``PProd
      | _ => e.getAppFn.isConstOf ``PProd.fst || e.getAppFn.isConstOf ``PProd.snd
    let isMatcher ← match e.getAppFn with
      | .const name _ => pure (← Meta.getMatcherInfo? name).isSome
      | _ => pure false
    if isProjection || isMatcher then
      let reduced ← Meta.whnf e
      if reduced != e then return .visit reduced
    return .continue)

private def casesOnNatural (type : Expr) (branch : Expr → MetaM Expr) : MetaM (Option Expr) := do
  let .forallE _ domain body _ := ← Meta.whnf type | return none
  unless domain.isConstOf ``Nat do return none
  Meta.withLocalDeclD (Name.mkSimple "index") domain fun index => do
    let motive ← Meta.mkLambdaFVars #[index] (body.instantiate1 index)
    let base ← branch (mkConst ``Nat.zero)
    let successor ← Meta.withLocalDeclD (Name.mkSimple "k") domain fun k => do
      Meta.mkLambdaFVars #[k] (← branch (mkApp (mkConst ``Nat.succ) k))
    let combined ← Meta.mkAppOptM ``Nat.casesOn #[some motive, some index, some base, some successor]
    return some (← Meta.mkLambdaFVars #[index] combined)

private def predecessorRecursion? (term : Expr) : MetaM (Option Expr) := do
  Meta.lambdaTelescope term fun parameters proof => do
    unless proof.getAppFn.isConstOf ``Nat.brecOn do return none
    let args := proof.getAppArgs
    unless args.size >= 3 do return none
    let motive := args[0]!
    let major := args[1]!
    let worker := args[2]!
    let nat := mkConst ``Nat
    let zero := mkConst ``Nat.zero
    let zeroTable ← Meta.mkAppOptM ``Nat.below #[some motive, some zero]
    let tableType ← Meta.whnf zeroTable
    unless tableType.isConstOf ``PUnit do return none
    let base ← reduceWorker worker #[zero, mkConst ``PUnit.unit tableType.constLevels!]
    let step? ← Meta.withLocalDeclD (Name.mkSimple "k") nat fun k => do
      Meta.withLocalDeclD (Name.mkSimple "ih") (mkApp motive k).headBeta fun ih => do
        let earlierType ← Meta.mkAppOptM ``Nat.below #[some motive, some k]
        Meta.withLocalDeclD (Name.mkSimple "earlier") earlierType fun earlier => do
          let table ← Meta.mkAppM ``PProd.mk #[ih, earlier]
          let successor := mkApp (mkConst ``Nat.succ) k
          let mut step ← reduceWorker worker #[successor, table]
          if step.containsFVar earlier.fvarId! then
            let some split ← casesOnNatural (mkApp motive successor) (fun index =>
              reduceWorker worker #[successor, table, index]) | return none
            step := split
          -- A use of the rest of the table needs a stronger induction hypothesis.
          if step.containsFVar earlier.fvarId! then return none
          -- Keep the intended successor goal even if the worker proves an
          -- unfolded form of it. The projection can then show the conversion.
          let goal := (mkApp motive successor).headBeta
          let checkedStep ← Meta.mkAppOptM ``id #[some goal, some step]
          return some (← Meta.mkLambdaFVars #[k, ih] checkedStep)
    let some step := step? | return none
    let induction ← Meta.mkAppOptM ``Nat.rec #[some motive, some base, some step, some major]
    let restored := mkAppN induction (args.extract 3 args.size)
    Meta.check restored
    unless ← Meta.isDefEq (← Meta.inferType restored) (← Meta.inferType proof) do return none
    return some (← Meta.mkLambdaFVars parameters restored)

/-- A proof can introduce binders that belong to the unfolding of its goal. -/
private partial def statementBoundary? (proof expected : Expr) (path : String) :
    MetaM (Option Json) := do
  let .lam n domain body bi := proof.consumeMData | return none
  if let .forallE _ _ target _ := expected.consumeMData then
    let name := (← getLCtx).getUnusedName n.eraseMacroScopes
    return ← Meta.withLocalDecl name bi domain fun x =>
      statementBoundary? (body.instantiate1 x) (target.instantiate1 x) (path ++ "/body")
  let actual ← Meta.inferType proof
  unless ← Meta.withTransparency .all (Meta.isDefEq actual expected) do
    throwError "proof type disagrees with the statement at its binder boundary"
  return some <| Json.mkObj [("source", toJson path), ("sourceType", toJson (← formula actual)),
    ("type", toJson (← formula expected)), ("defeq", toJson true)]

def premiseGraph (term statement : Expr) : MetaM Json := do
  -- The binding positions agree by type checking. Recursive proof elaboration
  -- can choose different names for those same variables.
  let aligned := alignLeadingBinders term statement
  let recovered ← try predecessorRecursion? aligned catch _ => pure none
  let term := recovered.getD aligned
  let nodes ← IO.mkRef #[]
  let dataNodes ← IO.mkRef #[]
  let declarations ← IO.mkRef ({} : ProofInventory)
  graphTerm term "root" nodes dataNodes declarations
  let dataStatement := "statement/data"
  graphData statement dataStatement nodes dataNodes declarations
  let signatures := (← declarations.get).signatures.toList.map fun (n, ty) => (n.toString, toJson ty)
  let boundary ← statementBoundary? term statement "root"
  let conclusion ← Meta.lambdaTelescope term fun xs proof => do
    let mut expected := statement
    for x in xs do
      let .forallE _ _ body _ ← Meta.whnf expected | throwError "missing theorem binder"
      expected := body.instantiate1 x
    let actual ← Meta.inferType proof
    unless ← Meta.withTransparency .all (Meta.isDefEq actual expected) do
      throwError "proof conclusion does not match the theorem"
    formula expected
  return Json.mkObj [("version", toJson 1), ("checksDefeq", toJson true), ("nodes", Json.arr (← nodes.get)),
    ("resultExpressions", Json.arr (← declarations.get).results),
    ("checksDataProofs", toJson true), ("completeData", toJson true), ("dataStatement", toJson dataStatement), ("dataNodes", Json.arr (← dataNodes.get)),
    ("declarations", Json.mkObj signatures), ("conclusion", toJson conclusion), ("statementBoundary", toJson boundary)]

def referenceNames (rows events : Array Json) : Array String := Id.run do
  let mut names : Std.HashSet String := {}
  for row in rows do
    for name in (row.getObjValAs? (Array String) "uses").toOption.getD #[] do
      names := names.insert name
  for event in events do
    for (isLocal, name) in (event.getObjValAs? (Array (Bool × String)) "using").toOption.getD #[] do
      if !isLocal then names := names.insert name
    for fact in (event.getObjValAs? (Array Json) "facts").toOption.getD #[] do
      let kind := (fact.getObjValAs? String "kind").toOption.getD ""
      if kind == "cited" || kind == "deduction" then
        if let .ok name := fact.getObjValAs? String "name" then
          names := names.insert name
  return names.toArray.qsort (· < ·)

private def declarationDoc (env docEnv : Environment) (n : Name) : IO (Option String) := do
  if let some doc ← Lean.findSimpleDocString? env n then return some doc
  Lean.findSimpleDocString? docEnv n

private def declarationSource (env docEnv : Environment) (n : Name) : CoreM Json := do
  let modul := (env.getModuleIdxFor? n).bind fun idx => env.header.moduleNames[idx]?
  let ranges ← match ← findDeclarationRanges? n with
    | some found => pure (some found)
    | none => withEnv docEnv (findDeclarationRanges? n)
  let some ranges := ranges | return Json.null
  let modul := modul.getD env.header.mainModule
  return Json.mkObj [("module", toJson modul.toString), ("line", toJson ranges.selectionRange.pos.line)]

def referenceInfo (env docEnv : Environment) (names : Array String) (structureDocs : Bool) : MetaM Json := do
  let mut out := []
  for name in names do
    let n := name.toName
    let some info := env.find? n | continue
    -- Imported theorem bodies may be hidden in module mode.
    unless ← Meta.isProp info.type do continue
    let modul := (env.getModuleIdxFor? n).bind fun idx => env.header.moduleNames[idx]?
    let doc ← declarationDoc env docEnv n
    let source ← declarationSource env docEnv n
    let eliminationRule ← isEliminationRule env info
    let views ← IO.mkRef #[]
    graphData info.type "display/reference" (← IO.mkRef #[]) views (← IO.mkRef {})
    let entry ← Meta.forallTelescope info.type fun xs body => do
      let binders ← statementBinders xs body structureDocs
      return Json.mkObj [("expressionNodes", Json.arr (← views.get)), ("binders", Json.arr binders), ("body", toJson (← formula body)),
        ("module", toJson (modul.map Name.toString)), ("doc", toJson doc), ("source", source),
        ("eliminationRule", toJson eliminationRule)]
    out := (name, entry) :: out
  return Json.mkObj out

partial def notationResult (type : Expr) : Expr :=
  if type.isForall then notationResult type.bindingBody! else type.consumeMData

/-- Give a propositional definition its mathematical condition. A Prop-valued
    structure with a single proof field is equivalent to the type of that field. -/
private def predicateDefinition (env : Environment) (info : ConstantInfo) : MetaM Json := do
  unless notationResult info.type == .sort .zero do return Json.null
  let .defnInfo _ := info | return Json.null
  Meta.forallTelescope info.type fun xs _ => do
    let app := mkAppN (mkConst info.name (info.levelParams.map Level.param)) xs
    let expanded ← Meta.withTransparency .all (Meta.whnf app)
    if expanded == app then return Json.null
    let head := expanded.getAppFn
    let args := expanded.getAppArgs
    let law ← if let .const name levels := head then
        if Lean.isStructure env name then
          let constructor := Lean.getStructureCtor env name
          if constructor.numFields == 1 && constructor.numParams == args.size then
            -- Reduce supplied operations before the constructor law applies them.
            let args ← args.mapM fun arg => do
              if arg.isApp && (← Meta.inferType arg).isForall then
                Meta.withTransparency .all (Meta.whnf arg)
              else pure arg
            let type ← Meta.inferType (mkAppN (mkConst constructor.name levels) args)
            if let .forallE _ field _ _ := type then
              if ← Meta.isProp field then Meta.withTransparency .all (Meta.whnf field)
              else pure expanded
            else pure expanded
          else pure expanded
        else pure expanded
      else pure expanded
    let binders ← xs.mapM fun x => do mathBinder (← x.fvarId!.getDecl)
    let law ← Core.betaReduce law
    return Json.mkObj [("binders", Json.arr binders), ("dependencies", toJson (law.getUsedConstants.map Name.toString)),
      ("body", toJson s!"({← formula app} <=> {← formula law})")]

def characterizedSymbol? (type : Expr) : Option Name := do
  let body := notationResult type
  guard (body.getAppFn.isConstOf ``Iff)
  let #[equality, condition] := body.getAppArgs | none
  guard (equality.getAppFn.isConstOf ``Eq)
  let #[_, left, right] := equality.getAppArgs | none
  let (output, application) := if left.isBVar then (left, right) else (right, left)
  guard output.isBVar
  let name ← application.getAppFn.constName?
  let args := application.getAppArgs
  guard (!args.isEmpty && args.all (fun x => x.isBVar && x != output) &&
    args.toList.eraseDups.length == args.size && !(condition.getUsedConstants.contains name))
  return name

/-- Build a separate proof graph for a local construction. Open only the
    actual auxiliary proof supplied to this field, never unrelated generated
    declarations. Keep the definition's parameters even for constant fields. -/
private def constructionProof (xs : Array Expr) (field actual : Expr) : MetaM Json := do
  let env ← getEnv
  let field := field.consumeMData
  let mut proof := field
  if let .const name levels := field.getAppFn then
    if let some (.thmInfo thm) := env.find? name then
      if (env.getModuleIdxFor? name).isNone && (← findDeclarationRanges? name).isNone then
        proof := (mkAppN (thm.value.instantiateLevelParams thm.levelParams levels) field.getAppArgs).headBeta
  Meta.check proof
  unless ← Meta.withTransparency .all (Meta.isDefEq (← Meta.inferType proof) actual) do
    throwError "the supplied proof does not establish this field"
  let term ← Meta.mkLambdaFVars xs proof
  let statement ← Meta.mkForallFVars xs actual
  if term.hasFVar || statement.hasFVar then throwError "unbound local in construction proof"
  -- Reopen the closed telescope outside the equation's local context. Reusing
  -- that context would shadow every parameter during proof graph extraction.
  Meta.withLCtx {} #[] do
    let mathType ← Meta.forallTelescope statement fun args goal => do
      let binders ← statementBinders args goal true
      return Json.mkObj [("binders", Json.arr binders), ("body", toJson (← formula goal))]
    return Json.mkObj [("mathType", mathType), ("premiseGraph", ← premiseGraph term statement),
      ("uses", toJson (term.getUsedConstants.map Name.toString))]

/-- A constructor equation can be read through its data projections. Check
    every projection at the actual parameters, including dependent proof fields.
    Never infer field roles from the printed record or an ellipsis. -/
private def projectedDefinition? (xs : Array Expr) (body : Expr) : MetaM (Option (Json × Array Name)) := do
  unless body.isAppOf ``Eq do return none
  let #[_, lhs, rhs] := body.getAppArgs | return none
  let rhs := rhs.consumeMData
  let .const name levels := rhs.getAppFn | return none
  let env ← getEnv
  let some object := lhs.getAppFn.constName? | return none
  let localDefinition := (env.getModuleIdxFor? object).isNone
  let some (.ctorInfo ctor) := env.find? name | return none
  let some structureInfo := Lean.getStructureInfo? env ctor.induct | return none
  let args := rhs.getAppArgs
  unless args.size == ctor.numParams + ctor.numFields do return none
  let params := args.extract 0 ctor.numParams
  let mut dataFields := #[]
  let mut projections := #[]
  let mut obligations := #[]
  for i in [:ctor.numFields] do
    let some proj := structureInfo.getProjFn? i | return none
    let some info := env.getProjectionFnInfo? proj | return none
    unless info.ctorName == name && info.i == i do return none
    let field := args[ctor.numParams + i]!
    let applied := mkAppN (mkConst proj levels) (params.push lhs)
    Meta.check applied
    let expected ← Meta.inferType applied
    let actual ← Meta.inferType field
    unless ← Meta.withTransparency .all (Meta.isDefEq actual expected) do return none
    unless ← Meta.withTransparency .all (Meta.isDefEq applied field) do return none
    let refs := Lean.collectFVars (Lean.collectFVars {} field) actual
    let origin := [("projection", toJson proj.toString), ("position", toJson i),
      ("freeBindings", toJson (refs.fvarIds.map fun id => id.name.toString)), ("defeq", toJson true)]
    if ← Meta.isProp expected then
      let mut obligation := Json.mkObj (("proposition", toJson (← formula actual)) ::
        ("dependencies", toJson (field.getUsedConstants.map Name.toString)) :: origin)
      if localDefinition then
        try
          obligation := obligation.setObjVal! "required" (toJson (← formula expected))
          let block ← constructionProof xs field actual
          obligation := obligation.setObjVal! "proof" block
        catch ex =>
          obligation := obligation.setObjVal! "gap" (toJson (← ex.toMessageData.toString))
      obligations := obligations.push obligation
    else
      let equation ← Meta.mkEq applied field
      projections := projections.push proj
      dataFields := dataFields.push (Json.mkObj (("body", toJson (← formula equation)) :: origin))
  if dataFields.isEmpty || obligations.isEmpty then return none
  let axioms ← if localDefinition then collectAxioms object else pure #[]
  return some (Json.mkObj [("owner", toJson ctor.induct.toString), ("constructor", toJson name.toString),
    ("object", toJson object.toString), ("application", toJson (← formula lhs)),
    ("local", toJson localDefinition), ("axioms", toJson (axioms.map Name.toString)),
    ("fieldCount", toJson ctor.numFields), ("dataFields", Json.arr dataFields),
    ("proofObligations", Json.arr obligations)], projections)

private def notationEquation (type : Expr) : MetaM Json :=
  Meta.forallTelescope type fun xs body => do
    let params ← xs.mapM fun x => do mathBinder (← x.fvarId!.getDecl)
    let mut equation := Json.mkObj [("binders", Json.arr params), ("body", toJson (← formula body))]
    let mut dependencies := type.getUsedConstants
    let projected ← try projectedDefinition? xs body catch _ => pure none
    if let some (fields, projections) := projected then
      equation := equation.setObjVal! "structure" fields
      dependencies := dependencies ++ projections
    return equation.setObjVal! "dependencies" (toJson (dependencies.map Name.toString))

/-- Classify an operation by applying it to fresh arguments and checking its
    action on a fresh point. The selected indices are in the explicit signature. -/
private def checkedMapAction? (info : ConstantInfo) : MetaM (Option Json) := do
  let .defnInfo _ := info | return none
  Meta.forallTelescope info.type fun xs resultType => do
    unless Lean.isStructure (← getEnv) ((← Meta.whnf resultType).getAppFn.constName?.getD .anonymous) do
      return none
    let explicit ← xs.filterM fun x => return (← x.fvarId!.getDecl).binderInfo.isExplicit
    unless explicit.size ≤ 2 do return none
    let application := mkAppN (mkConst info.name (info.levelParams.map Level.param)) xs
    let some action ← Meta.coerceToFunction? application | return none
    let .forallE binder domain codomain bi ← Meta.whnf (← Meta.inferType action) | return none
    let result := fun (kind : String) (operands : Array Nat) =>
      some <| Json.mkObj [("kind", toJson kind), ("operands", toJson operands)]
    let equal := fun a b => Meta.withNewMCtxDepth <| Meta.withTransparency .all <| Meta.isDefEq a b
    -- The notation can stand for the bundled result only when its action determines it.
    let family := #[some resultType, some domain, some (.lam binder domain codomain bi), none]
    let coe ← Meta.mkAppOptM "DFunLike.coe".toName (family.push (some application))
    unless ← equal action coe do return none
    Meta.check (← Meta.mkAppOptM "DFunLike.coe_injective".toName family)
    Meta.withLocalDeclD ((← getLCtx).getUnusedName `point) domain fun point => do
      let value := mkApp action point
      if explicit.isEmpty && (← equal value point) then
        return result "identity" #[]
      if let #[carrier] := explicit then
        if (← Meta.inferType carrier).isSort && (← equal carrier domain) && (← equal value point) then
          return result "identity" #[0]
      let maps ← explicit.mapM fun x => do
        if (← Meta.whnf (← Meta.inferType x)).isForall then return some x
        Meta.coerceToFunction? x
      if let #[some first, some second] := maps then
        for (outer, inner, slots) in [(first, second, #[0, 1]), (second, first, #[1, 0])] do
          let composed := mkApp outer (mkApp inner point)
          let valid ← try
            Meta.check composed
            pure true
          catch _ => pure false
          if valid && (← equal value composed) then
            return result "composition" slots
      if let #[some forward] := maps then
        let .forallE _ source _ _ ← Meta.whnf (← Meta.inferType forward) | return none
        let family ← Meta.inferType explicit[0]!
        let args := #[some family, some source, some domain, none, some explicit[0]!]
        -- The general checked equivalence interface certifies the inverse.
        -- Its forward action must agree with the registered function coercion.
        let inverse ← Meta.mkAppOptM "EquivLike.inv".toName args
        let coe ← Meta.mkAppOptM "EquivLike.coe".toName args
        unless (← equal forward coe) && (← equal value (mkApp inverse point)) do return none
        let left ← Meta.mkAppOptM "EquivLike.left_inv".toName args
        let right ← Meta.mkAppOptM "EquivLike.right_inv".toName args
        Meta.check left
        Meta.check right
        return result "inverse" #[0]
      return none

/-- A bundled map can stand for its only data field if Lean's selected
    coercion to a function agrees with that projection on a fresh receiver. -/
private def functionProjection (env : Environment) (info : ConstantInfo) : MetaM Bool := do
  let some proj := env.getProjectionFnInfo? info.name | return false
  let some (.ctorInfo ctor) := env.find? proj.ctorName | return false
  Meta.forallBoundedTelescope info.type (some (proj.numParams + 1)) fun xs result => do
    unless xs.size == proj.numParams + 1 && result.isForall do return false
    let receiver := xs[proj.numParams]!
    unless (← receiver.fvarId!.getDecl).binderInfo.isExplicit do return false
    for p in xs.extract 0 proj.numParams do
      if (← p.fvarId!.getDecl).binderInfo.isExplicit then return false
    let some coe ← Meta.coerceToFunction? receiver | return false
    let field := mkAppN (mkConst info.name (info.levelParams.map Level.param)) xs
    unless ← Meta.withTransparency .all (Meta.isDefEq field coe) do return false
    Meta.forallTelescope ctor.type fun args _ => do
      for i in [:ctor.numFields] do
        if i != proj.i && !(← Meta.isProof args[ctor.numParams + i]!) then return false
      return true

def notationInfo (env docEnv : Environment) (rows : Array Json) (references operators : Array String) :
    MetaM (Json × Array String) := do
  let mut constructionRefs : Std.HashSet String := {}
  let mut names : Std.HashSet Name := {}
  let mut declarations := references ++ operators
  for row in rows do
    if let .ok name := row.getObjValAs? String "name" then
      declarations := declarations.push name
  for printed in declarations do
    let name := printed.toName
    let some info := env.find? name | continue
    names := names.insert name
    for symbol in info.type.getUsedConstants do
      names := names.insert symbol
  let roots := names
  let mut characterizations : Std.HashMap Name (Name × Expr) := {}
  for (name, info) in env.constants.map₁ do
    let some symbol := characterizedSymbol? info.type | continue
    if !names.contains symbol || name.isInternal then continue
    let some symbolInfo := env.find? symbol | continue
    unless symbolInfo.hasValue do continue
    let type ← Meta.forallTelescope info.type fun xs _ => do
      if ← xs.anyM (fun x => do Meta.isProp (← Meta.inferType x)) then pure none else pure (some info.type)
    let some type := type | continue
    if let some (old, _) := characterizations[symbol]? then
      unless Name.lt name old do continue
    characterizations := characterizations.insert symbol (name, type)
  let mut out := []
  let mut pending := names.toArray.qsort Name.lt |>.toList
  while let name :: rest := pending do
    pending := rest
    let some info := env.find? name | continue
    if ← Meta.isProp info.type then continue
    let display := privateToUserName name
    if display.isInternal || display.hasMacroScopes then continue
    let doc ← declarationDoc env docEnv name
    let isCls := Lean.isClass env name
    let moduleName := (env.getModuleIdxFor? name).map fun i => env.header.moduleNames[i]!.toString
    let mut dependencies := info.type.getUsedConstants
    let record := Lean.isStructure env name
    let describeRecord := record && (isCls || roots.contains name && moduleName.isNone)
    let (fields, laws) ← if describeRecord then
      let ctor := Lean.getStructureCtor env name
      Meta.forallBoundedTelescope ctor.type (some ctor.numParams) fun _ rest => do
        Meta.forallTelescope rest fun members _ => do
          let mut fields := #[]
          let mut laws := #[]
          for i in [:members.size] do
            let member := members[i]!
            let type ← Meta.inferType member
            if ← Meta.isProp type then
              laws := laws.push (← formula type)
            else
              let binder ← mathBinder (← member.fvarId!.getDecl)
              let projection := (Lean.getStructureInfo? env name).bind (·.getProjFn? i)
              fields := fields.push (binder.setObjVal! "projectionName" (toJson (projection.map Name.toString)))
          return (fields, laws)
      else pure (#[], #[])
    -- Local structures have no library reference to stand for their laws.
    if describeRecord && moduleName.isNone then
      dependencies := dependencies ++ (Lean.getStructureCtor env name).type.getUsedConstants
    let value ← if roots.contains name && info.hasValue && !isCls && (doc.isSome || moduleName.isNone) then
      -- A library definition with one checked equation can be presented directly.
      let equations := (← Lean.Meta.getEqnsFor? name).getD #[]
      if equations.size == 1 then
        if let some equation := (← getEnv).find? equations[0]! then
          notationEquation equation.type
        else pure Json.null
      else pure Json.null
      else pure Json.null
    let value ← if value == Json.null then
      if let some (_, type) := characterizations[name]? then
        notationEquation type
      else pure Json.null
      else pure value
    let value ← if value == Json.null && roots.contains name && !isCls then predicateDefinition env info else pure value
    let refs := (value.getObjValAs? (Array String) "dependencies").toOption.getD #[]
    if let .ok record := value.getObjVal? "structure" then
      for field in (record.getObjValAs? (Array Json) "proofObligations").toOption.getD #[] do
        let .ok proof := field.getObjVal? "proof" | continue
        for used in (proof.getObjValAs? (Array String) "uses").toOption.getD #[] do
          if constructionRefs.contains used then continue
          constructionRefs := constructionRefs.insert used
          let some constant := env.find? used.toName | continue
          dependencies := dependencies ++ constant.type.getUsedConstants
    -- Follow signatures and equations that the renderer can actually select.
    -- New signature-only entries never start a new chain of definitions.
    for dep in dependencies ++ refs.map String.toName do
      if !names.contains dep then
        names := names.insert dep
        pending := dep :: pending
    let signature ← Meta.forallTelescope info.type fun xs body => do
      let params ← statementBinders xs body false
      -- A one-field proposition is equivalent to the field's type by
      -- construction and projection. Keep the actual parameter identities.
      let mut law := Json.null
      if record && !isCls && roots.contains name && body.isProp then
        let ctor := Lean.getStructureCtor env name
        if ctor.numParams == xs.size && ctor.numFields == 1 then
          if let some proj := (Lean.getStructureInfo? env name).bind (·.getProjFn? 0) then
            let levels := info.levelParams.map Level.param
            let target := mkAppN (mkConst name levels) xs
            let ctorFn := mkAppN (mkConst ctor.name levels) xs
            let projFn := mkAppN (mkConst proj levels) xs
            if let .forallE _ field _ _ ← Meta.inferType ctorFn then
              if (← Meta.isProp field) && (← Meta.isDefEq (← Meta.inferType ctorFn) (← mkArrow field target)) &&
                  (← Meta.isDefEq (← Meta.inferType projFn) (← mkArrow target field)) then
                let views ← IO.mkRef #[]
                graphData field "display/law" (← IO.mkRef #[]) views (← IO.mkRef {})
                law := Json.mkObj [("constructor", toJson ctor.name.toString),
                  ("projection", toJson proj.toString), ("nodes", Json.arr (← views.get))]
      return Json.mkObj [("singleLaw", law), ("binders", Json.arr params), ("body", toJson (← formula body)),
        ("typeResult", toJson body.isSort), ("universeArity", toJson info.levelParams.length)]
    let functionCoercion := (← Meta.getCoeFnInfo? name).filter (·.type == .coeFun)
    let projectsFunction ← try functionProjection env info catch _ => pure false
    let mapAction ← if roots.contains name then
      try checkedMapAction? info catch _ => pure none
      else pure none
    let source ← if roots.contains name then declarationSource env docEnv name else pure Json.null
    out := (name.toString, Json.mkObj [("display", toJson display.toString), ("doc", toJson doc), ("class", toJson isCls),
       ("source", source),
       ("module", toJson moduleName),
       ("mapAction", mapAction.getD Json.null),
       ("functionProjection", toJson projectsFunction),
      ("functionCoercion", toJson (functionCoercion.map fun fn => Json.mkObj [
        ("arguments", toJson fn.numArgs), ("operand", toJson fn.coercee)])),
      ("fields", Json.arr fields), ("laws", toJson laws), ("signature", signature), ("equation", value),
      ("eliminationRule", toJson (← isEliminationRule env info)),
      ("projection", toJson ((env.getProjectionFnInfo? name).map (·.i + 1)))]) :: out
  return (Json.mkObj out, constructionRefs.toArray.qsort (· < ·))

/-- Detect a stored binary relation on a structure's carrier. -/
private def hasBinaryRelation (env : Environment) (name : Name) : MetaM Bool := do
  let ctor := Lean.getStructureCtor env name
  Meta.forallBoundedTelescope ctor.type (some ctor.numParams) fun params fields => do
    let some carrier := params[0]? | return false
    unless (← Meta.inferType carrier).isSort do return false
    Meta.forallTelescope fields fun members _ => do
      members.anyM fun member => do
        Meta.forallTelescope (← Meta.inferType member) fun xs result => do
          unless xs.size == 2 && result == .sort .zero do return false
          xs.allM fun x => return (← Meta.inferType x) == carrier

/-- Read the class hierarchy from the elaborated environment and its documentation layer. -/
def structureInfo (env docEnv : Environment) (inventory : Json) : MetaM Json := do
  let .ok entries := inventory.getObj? | return Json.mkObj []
  let mut pending := entries.toList.filterMap fun (name, entry) =>
    if (entry.getObjValAs? Bool "class").toOption == some true then
      some name.toName
    else none
  let mut seen : Std.HashSet Name := {}
  let mut output := []
  while let name :: rest := pending do
    pending := rest
    if seen.contains name then continue
    seen := seen.insert name
    let some shape := Lean.getStructureInfo? env name | continue
    let parentNames := shape.parentInfo.toList.map (·.structName)
    pending := parentNames ++ pending
    let doc ← match ← Lean.findSimpleDocString? env name with
      | some doc => pure (some doc)
      | none => Lean.findSimpleDocString? docEnv name
    let module := (env.getModuleIdxFor? name).map fun idx => env.header.moduleNames[idx]!.toString
    let relation ← hasBinaryRelation env name
    output := (name.toString, Json.mkObj [("doc", toJson doc), ("module", toJson module), ("relation", toJson relation),
      ("parents", toJson (parentNames.map Name.toString)), ("fields", toJson (shape.fieldNames.map Name.toString))]) :: output
  return Json.mkObj output

/-- Keep actual implicit carriers of local definitions, indexed by the
    parameter position of the checked application. A varying or bound type
    must not be presented as a single concrete specialization. -/
private def objectInstances (env : Environment) (body : Expr) : MetaM (Array Json) := do
  let results ← IO.mkRef (#[] : Array Json)
  body.forEach fun e => do
    unless e.isApp do return
    let some name := e.getAppFn.constName? | return
    if (env.getModuleIdxFor? name).isSome then return
    let some (.defnInfo info) := env.find? name | return
    let args := e.getAppArgs
    unless args.size == binderArity info.type do return
    let mut type := info.type
    for i in [:args.size] do
      let .forallE _ domain rest bi := type.consumeMData | break
      let arg := args[i]!
      if domain.isSort && !bi.isExplicit && !bi.isInstImplicit then
        let concrete := !arg.hasLooseBVars && !arg.hasFVar && !arg.hasMVar
        let value ← if concrete then formula arg else pure ""
        results.modify (·.push (Json.mkObj [("object", toJson name.toString),
          ("position", toJson i), ("value", toJson value)]))
      type := rest.instantiate1 arg
  results.get

/-- A theorem can state a named proposition and supply another theorem as its
    whole proof. Expose the proposition's own binders only after Lean checks the
    expanded statement and the cited application at those binders. -/
private def forwardedStatement? (statement proof : Expr) : MetaM (Option (Expr × Expr × Json)) := do
  let .const alias _ := statement.consumeMData | return none
  let .defnInfo _ ← getConstInfo alias | return none
  let some callee := proof.consumeMData.getAppFn.constName? | return none
  unless (← getConstInfo callee).isTheorem do return none
  let expanded ← Meta.whnf statement
  unless expanded.isForall && (← Meta.isDefEq statement expanded) do return none
  let applied ← Meta.forallTelescope expanded fun xs _ =>
    Meta.mkLambdaFVars xs (mkAppN proof.consumeMData xs)
  Meta.check applied
  unless ← Meta.isDefEq (← Meta.inferType applied) statement do return none
  return some (expanded, applied, Json.mkObj [
    ("alias", toJson alias.toString), ("callee", toJson callee.toString),
    ("defeq", toJson true), ("expanded", toJson (← formula expanded))])

def symbolDeclarations (env : Environment) (map : FileMap) (structureDocs : Bool) : MetaM (Array Json) := do
  let mut rows := #[]
  for (n, ci) in env.constants.map₂.toList do
    let .thmInfo thm := ci | continue
    let some r ← findDeclarationRanges? n | continue
    let proof ← withOptions (fun o => (o.setBool `pp.proofs true).setBool `pp.deepTerms true) do
      pure (← Meta.ppExpr thm.value).pretty
    let view ← forwardedStatement? thm.type thm.value
    let (statement, term, expansion) := view.getD (thm.type, thm.value, Json.null)
    let mathType ← Meta.forallTelescope statement fun xs body => do
      let binders ← statementBinders xs body structureDocs
      return Json.mkObj [("binders", Json.arr binders), ("body", toJson (← formula body))]
    let termStep ← Meta.lambdaTelescope term fun xs body => do
      let some deduction ← applicationMethod? body | return Json.null
      let binders ← xs.mapM fun x => do mathBinder (← x.fvarId!.getDecl)
      let target ← formula (← Meta.inferType body)
      let goal := Json.mkObj [("id", "root"), ("binders", Json.arr binders), ("target", toJson target)]
      return Json.mkObj [("before", Json.arr #[goal]), ("after", Json.arr #[]),
        ("facts", Json.arr #[deduction]), ("using", Json.arr #[]), ("syntaxKind", "term")]
    rows := rows.push <| Json.mkObj [
      ("premiseGraph", ← premiseGraph term statement),
      ("statementExpansion", expansion),
      ("objectInstances", Json.arr (← objectInstances env statement)),
      ("name", toJson n.toString), ("display", toJson (privateToUserName n).toString),
      ("doc", toJson (← Lean.findSimpleDocString? env n)),
      ("source", ← declarationSource env env n),
      ("theoremTypeHash", toJson (toString (hash thm.type))),
      ("start", toJson (map.ofPosition r.range.pos).byteIdx), ("end", toJson (map.ofPosition r.range.endPos).byteIdx),
      ("statement", toJson (← formula thm.type)), ("mathType", mathType), ("term", toJson proof),
      ("termStep", termStep),
      ("uses", toJson ((thm.value.getUsedConstants.qsort Name.lt).map Name.toString)),
      ("axioms", toJson ((← collectAxioms n).map Name.toString))]
  return rows

-- Traverse the parser snapshots directly. Older Lean releases do not expose
-- the command fold, but both versions provide the elaborator's info trees.
private partial def commandInfoTrees (cmd : Language.Lean.CommandParsedSnapshot)
    (trees : Array InfoTree := #[]) : Array InfoTree :=
  let trees := match cmd.elabSnap.infoTreeSnap.get.infoTree? with
    | some tree => trees.push tree
    | none => trees
  match cmd.nextCmdSnap? with
  | none => trees
  | some next => commandInfoTrees next.get trees

unsafe def extract (file moduleName output : String) (focus := "") (symbols := false)
    (structureDocs := false) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let input ← IO.FS.readFile file
  let ictx := Parser.mkInputContext input file
  let opts := Elab.async.set {} false
  let snap ← Language.Lean.process (fun header => pure (.ok {
    imports := header.imports, isModule := header.isModule, mainModuleName := moduleName.toName,
    opts, trustLevel := 0, plugins := #[] })) none { ictx with }
  let hasErrors ← (Language.toSnapshotTree snap).runAndReport opts false {}
  if hasErrors then throw <| IO.userError "Lean rejected the source file"
  let some state := Language.Lean.waitForFinalCmdState? snap | throw <| IO.userError "missing final state"
  let env := state.env.setExporting false
  let some header := snap.result?.bind (fun s => s.processedSnap.get.result?)
    | throw <| IO.userError "missing processed header"
  let trees := commandInfoTrees header.firstCmdSnap.get
  if symbols then
    -- Docs and editor ranges of dependency modules can live in the server layer.
    let docs ← try importModules (level := .server) env.imports opts catch _ => pure env
    let notations ← IO.mkRef ({} : NotationIndex)
    -- The graph includes every argument and universe in the module.
    -- Budget the extraction pass separately from checking the user's source.
    let core : Core.Context := {
      fileName := file
      fileMap := ictx.fileMap
      options := opts.set `maxHeartbeats (800000 : Nat)
      maxHeartbeats := 800000 * 1000 }
    let (rows, _) ← (captureNotation notations (symbolDeclarations env ictx.fileMap structureDocs)).toIO core { env }
    let events ← IO.mkRef #[]
    for tree in trees do symbolSteps tree none events (collectAnchors tree ictx.fileMap {}) notations
    let events ← events.get
    let names := referenceNames rows events
    let (refs, _) ← (captureNotation notations (referenceInfo env docs names structureDocs)).toIO core { env }
    let checked ← notations.get
    let operatorNames : Std.HashSet String := checked.toList.foldl
      (fun found (_, ops) => ops.foldl (fun found op => found.insert op.declaration) found) {}
    let ((symbols, constructionNames), _) ← (captureNotation notations
      (notationInfo env docs rows names operatorNames.toArray)).toIO core { env }
    let extra := constructionNames.filter (!names.contains ·)
    let (constructionRefs, _) ← (captureNotation notations (referenceInfo env docs extra structureDocs)).toIO core { env }
    let .ok baseEntries := refs.getObj? | throw <| IO.userError "invalid references"
    let .ok extraEntries := constructionRefs.getObj? | throw <| IO.userError "invalid construction references"
    let refs := Json.mkObj (baseEntries.toList ++ extraEntries.toList)
    let operators ← notations.get
    let typeOperators : Std.HashSet String := operators.toList.foldl
      (fun names (_, ops) => ops.foldl (fun names op =>
        if op.typeApplication then names.insert op.declaration else names) names) {}
    let descriptions ← typeOperators.toArray.filterMapM fun name => do
      return (← declarationDoc env docs name.toName).map fun doc => (name, toJson doc)
    let mut data := [("format", toJson "lean-symbols-2"), ("lean", toJson Lean.versionString),
      ("declarations", Json.arr rows), ("steps", Json.arr events), ("referenceInfo", refs),
      ("imports", toJson (env.imports.map (·.module.toString))),
      ("notationInfo", symbols),
      ("checkedNotation", Json.mkObj (operators.toList.map fun (text, ops) => (text, toJson ops))),
      ("notationOperatorDocs", Json.mkObj descriptions.toList)]
    if structureDocs then
      -- The imported documentation extension entries are available at this level.
      let (structures, _) ← (structureInfo env docs symbols).toIO { fileName := file, fileMap := ictx.fileMap } { env }
      data := ("structureInfo", structures) :: data
    IO.FS.writeFile output (Json.mkObj data).compress
    return
  let (decls, _, _) ← (declarations env).toIO { fileName := file, fileMap := ictx.fileMap } { env }
  let events ← IO.mkRef ({} : Events)
  for tree in trees do walk tree none events focus (collectAnchors tree ictx.fileMap {})
  let data := Json.mkObj [("module", toJson moduleName), ("lean", toJson Lean.versionString),
    ("declarations", toJson decls), ("events", toJson (← events.get))]
  IO.FS.writeFile output data.compress

end ProofReader

unsafe def main (args : List String) : IO Unit := do
  match args with
  | [file, moduleName, output, "--symbols", "--structure-docs"] =>
    ProofReader.extract file moduleName output "" true true
  | [file, moduleName, output, "--symbols"] => ProofReader.extract file moduleName output "" true
  | [file, moduleName, output] => ProofReader.extract file moduleName output
  | [file, moduleName, output, focus] => ProofReader.extract file moduleName output focus
  | _ => throw <| IO.userError "expected source, module, output and optional callee"
