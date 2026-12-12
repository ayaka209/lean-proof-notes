**Theorem 1**

$$
X\text{ is a topological space},\quad x\in X
$$

$$
\operatorname{continuous}\left(\operatorname{fixed\,map}\left(x\right)\right)
$$

$$
\text{where }\operatorname{fixed\,map}\left(x\right) = \left(x_{1}\mapsto x\right)
$$

**Proof**

Apply [L1] with

$$
\mathit{self} = \operatorname{fixed\,map}\left(x\right)
$$

This gives the conclusion.

For the construction, see [C1].

**Referenced results**

**[L1]**

$$
\begin{gathered}
X\text{ is a topological space},\quad Y\text{ is a topological space}, \\
\mathit{self}\in C\left(\left(X,Y\right)\right)
\end{gathered}
$$

$$
\operatorname{continuous}\left(\mathit{self}\right)
$$

Lean source · `Mathlib.Topology.ContinuousMap.Defs`, line 36.

**Theorem 2**

$$
1\in M\text{ is distinguished}
$$

$$
\left(\operatorname{unit\,map}\left(M\right)\right)\left(1\right) = 1
$$

$$
\text{where }\operatorname{unit\,map}\left(M\right) = \left(x\mapsto 1\right)
$$

**Proof**

Apply [L2] with

$$
\mathit{self} = \operatorname{unit\,map}\left(M\right)
$$

This gives the conclusion.

For the construction, see [C2].

**Referenced results**

**[L2]** The proposition that the function preserves 1

$$
\begin{gathered}
1\in M\text{ is distinguished},\quad 1\in N\text{ is distinguished}, \\
\mathit{self}\in \mathsf f_{2}\left(M,N\right)
\end{gathered}
$$

$$
\mathit{self}\left(1\right) = 1
$$

Lean source · `Mathlib.Algebra.Group.Hom.Defs`, line 182.

**Notation**

$$
\mathsf f_{2}
$$

[Library definition](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Group/Hom/Defs.html#OneHom)

$$
1\in M\text{ is distinguished},\quad 1\in N\text{ is distinguished}
$$

$$
\mathsf f_{2}\left(M,N\right)\colon \text{sets}
$$

**Theorem 3**

$$
1\in M\text{ is distinguished}
$$

$$
\left(\operatorname{unit\,map}\left(M\right)\right)\left(1\right) = 1 \land \left(\operatorname{id}_{M}\right)\left(1\right) = 1
$$

**Proof**

Apply [L2] to

$$
\operatorname{unit\,map}\left(M\right)
$$

$$
\left(\operatorname{unit\,map}\left(M\right)\right)\left(1\right) = 1\qquad\text{[F3.1]}
$$

For the construction, see [C2].

Apply [L2] to

$$
\operatorname{id}_{M}
$$

$$
\left(\operatorname{id}_{M}\right)\left(1\right) = 1\qquad\text{[F3.2]}
$$

For the construction, see [C3].

By [L3], we obtain:

$$
\text{[F3.1]},\quad \text{[F3.2]}\quad\Longrightarrow\quad \left(\operatorname{unit\,map}\left(M\right)\right)\left(1\right) = 1 \land \left(\operatorname{id}_{M}\right)\left(1\right) = 1
$$

**Referenced results**

**[L3]**

$$
a,b\colon \text{proposition}
$$

$$
a,\quad b\quad\Longrightarrow\quad a \land b
$$

Lean source · `Init.Prelude`, line 653.

**Construction [C1]**

$$
X\text{ is a topological space},\quad x\in X
$$

For the object

$$
\operatorname{fixed\,map}\left(x\right)
$$

we verify

$$
\operatorname{continuous}\left(x_{1}\mapsto x\right)
$$

**Proof**

By [L4], the conclusion follows.

**Referenced results**

**[L4]**

$$
X\text{ is a topological space},\quad Y\text{ is a topological space},\quad y\in Y
$$

$$
\operatorname{continuous}\left(x\mapsto y\right)
$$

Lean source · `Mathlib.Topology.Continuous`, line 163.

**Construction [C2]**

$$
\text{set }M,\quad 1\in M\text{ is distinguished}
$$

For the object

$$
\operatorname{unit\,map}\left(M\right)
$$

we verify

$$
\left(\operatorname{unit\,map}\left(M\right)\right)\left(1\right) = 1
$$

Substituting the defining data gives

$$
1 = 1
$$

**Proof**

By reflexivity, the conclusion follows.

**Construction [C3]**

$$
\text{set }M,\quad 1\in M\text{ is distinguished}
$$

For the object

$$
\operatorname{id}_{M}
$$

we verify

$$
\left(\operatorname{id}_{M}\right)\left(1\right) = 1
$$

Substituting the defining data gives

$$
1 = 1
$$

**Proof**

By reflexivity, the conclusion follows.
