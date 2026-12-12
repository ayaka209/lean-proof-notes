**Theorem 1**

```math
X\text{ is a topological space},\quad x\in X
```

```math
\mathop{\mathrm{continuous}}\nolimits\left(\mathop{\mathrm{fixed\,map}}\nolimits\left(x\right)\right)
```

```math
\text{where }\mathop{\mathrm{fixed\,map}}\nolimits\left(x\right) = \left(x_{1}\mapsto x\right)
```

**Proof**

Apply [L1] with

```math
\mathit{self} = \mathop{\mathrm{fixed\,map}}\nolimits\left(x\right)
```

This gives the conclusion.

For the construction, see [C1].

**Referenced results**

**[L1]**

```math
\begin{gathered}
X\text{ is a topological space},\quad Y\text{ is a topological space},
\\ \mathit{self}\in C\left(\left(X,Y\right)\right)
\end{gathered}
```

```math
\mathop{\mathrm{continuous}}\nolimits\left(\mathit{self}\right)
```

Lean source · `Mathlib.Topology.ContinuousMap.Defs`, line 36.

**Theorem 2**

```math
1\in M\text{ is distinguished}
```

```math
\left(\mathop{\mathrm{unit\,map}}\nolimits\left(M\right)\right)\left(1\right) = 1
```

```math
\text{where }\mathop{\mathrm{unit\,map}}\nolimits\left(M\right) = \left(x\mapsto 1\right)
```

**Proof**

Apply [L2] with

```math
\mathit{self} = \mathop{\mathrm{unit\,map}}\nolimits\left(M\right)
```

This gives the conclusion.

For the construction, see [C2].

**Referenced results**

**[L2]** The proposition that the function preserves 1

```math
\begin{gathered}
1\in M\text{ is distinguished},\quad 1\in N\text{ is distinguished},
\\ \mathit{self}\in \mathsf f_{2}\left(M,N\right)
\end{gathered}
```

```math
\mathit{self}\left(1\right) = 1
```

Lean source · `Mathlib.Algebra.Group.Hom.Defs`, line 182.

**Notation**

```math
\mathsf f_{2}
```

[Library definition](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Group/Hom/Defs.html#OneHom)

```math
1\in M\text{ is distinguished},\quad 1\in N\text{ is distinguished}
```

```math
\mathsf f_{2}\left(M,N\right)\colon \text{sets}
```

**Theorem 3**

```math
1\in M\text{ is distinguished}
```

```math
\left(\mathop{\mathrm{unit\,map}}\nolimits\left(M\right)\right)\left(1\right) = 1 \land \left(\mathop{\mathrm{id}}\nolimits_{M}\right)\left(1\right) = 1
```

**Proof**

Apply [L2] to

```math
\mathop{\mathrm{unit\,map}}\nolimits\left(M\right)
```

```math
\left(\mathop{\mathrm{unit\,map}}\nolimits\left(M\right)\right)\left(1\right) = 1\qquad\text{[F3.1]}
```

For the construction, see [C2].

Apply [L2] to

```math
\mathop{\mathrm{id}}\nolimits_{M}
```

```math
\left(\mathop{\mathrm{id}}\nolimits_{M}\right)\left(1\right) = 1\qquad\text{[F3.2]}
```

For the construction, see [C3].

By [L3], we obtain:

```math
\text{[F3.1]},\quad \text{[F3.2]}\quad\Longrightarrow\quad \left(\mathop{\mathrm{unit\,map}}\nolimits\left(M\right)\right)\left(1\right) = 1 \land \left(\mathop{\mathrm{id}}\nolimits_{M}\right)\left(1\right) = 1
```

**Referenced results**

**[L3]**

```math
a,b\colon \text{proposition}
```

```math
a,\quad b\quad\Longrightarrow\quad a \land b
```

Lean source · `Init.Prelude`, line 653.

**Construction [C1]**

```math
X\text{ is a topological space},\quad x\in X
```

For the object

```math
\mathop{\mathrm{fixed\,map}}\nolimits\left(x\right)
```

we verify

```math
\mathop{\mathrm{continuous}}\nolimits\left(x_{1}\mapsto x\right)
```

**Proof**

By [L4], the conclusion follows.

**Referenced results**

**[L4]**

```math
X\text{ is a topological space},\quad Y\text{ is a topological space},\quad y\in Y
```

```math
\mathop{\mathrm{continuous}}\nolimits\left(x\mapsto y\right)
```

Lean source · `Mathlib.Topology.Continuous`, line 163.

**Construction [C2]**

```math
\text{set }M,\quad 1\in M\text{ is distinguished}
```

For the object

```math
\mathop{\mathrm{unit\,map}}\nolimits\left(M\right)
```

we verify

```math
\left(\mathop{\mathrm{unit\,map}}\nolimits\left(M\right)\right)\left(1\right) = 1
```

Substituting the defining data gives

```math
1 = 1
```

**Proof**

By reflexivity, the conclusion follows.

**Construction [C3]**

```math
\text{set }M,\quad 1\in M\text{ is distinguished}
```

For the object

```math
\mathop{\mathrm{id}}\nolimits_{M}
```

we verify

```math
\left(\mathop{\mathrm{id}}\nolimits_{M}\right)\left(1\right) = 1
```

Substituting the defining data gives

```math
1 = 1
```

**Proof**

By reflexivity, the conclusion follows.
