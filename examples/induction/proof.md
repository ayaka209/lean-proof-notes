**Theorem 1**

```math
n\in \mathbb N
```

```math
n < 2^{n}
```

**Proof**

We use induction on

```math
n
```

**Base case.**

By simplification using [L1], [L2], we obtain:

```math
0 < 2^{0}
```

**Induction step.**

**Subproof.**

Fix

```math
n_{1}\in \mathbb N
```

Assume

```math
n_{1} < 2^{n_{1}}
```

By [L3], we obtain:

```math
n_{1} < 2^{n_{1}}\quad\Longrightarrow\quad 0 < 2^{n_{1}}\qquad\text{[F1.1]}
```

```math
n_{1} < 2^{n_{1}}\quad\Longrightarrow\quad n_{1} + 1 \le 2^{n_{1}}\quad\text{(By definition)}\qquad\text{[F1.2]}
```

By [L4], we obtain:

```math
\text{[F1.1]}\; 0 < 2^{n_{1}}\quad\Longrightarrow\quad 2^{n_{1}} < 2^{n_{1}} + 2^{n_{1}}\qquad\text{[F1.3]}
```

```math
\text{[F1.2]},\quad \text{[F1.3]}\quad\Longrightarrow\quad n_{1} + 1 < 2^{n_{1}} + 2^{n_{1}}\quad\text{(By transitivity)}\qquad\text{[F1.4]}
```

By [L5], we obtain:

```math
2^{n_{1} + 1} = 2^{n_{1}} + 2^{n_{1}}\qquad\text{[F1.5]}
```

By [L6], we obtain:

```math
\text{[F1.5]}\quad\Longrightarrow\quad 2^{n_{1}} + 2^{n_{1}} = 2^{n_{1} + 1}\qquad\text{[F1.6]}
```

```math
\text{[F1.4]}\; n_{1} + 1 < 2^{n_{1}} + 2^{n_{1}},\quad \text{[F1.6]}\; 2^{n_{1}} + 2^{n_{1}} = 2^{n_{1} + 1}\quad\Longrightarrow\quad n_{1} + 1 < 2^{n_{1} + 1}\quad\text{(By transitivity)}
```

This establishes

```math
\forall n_{1}\in \mathbb N,\quad \bigl(n_{1} < 2^{n_{1}} \Rightarrow n_{1} + 1 < 2^{n_{1} + 1}\bigr)
```

This establishes

```math
n < 2^{n}
```

**Referenced results**

**[L1]**

```math
M\text{ is a monoid},\quad a\in M
```

```math
a^{0} = 1
```

Lean source · `Mathlib.Algebra.Group.Monoid`, line 406.

**[L2]**

```math
\begin{gathered}
0,1\in α\text{ are distinguished},\quad α\text{ is a partially ordered set},\quad 0\le 1\text{ in }α,
\\ 1 \ne 0
\end{gathered}
```

```math
\left(0 < 1\right) = \top
```

**[L3]**

```math
a,b\in \mathbb N
```

```math
a < b\quad\Longrightarrow\quad 0 < b
```

Lean source · `Init.Data.Nat.Basic`, line 344.

**[L4]**

```math
k,n\in \mathbb N
```

```math
0 < k\quad\Longrightarrow\quad n < n + k
```

Lean source · `Init.Data.Nat.Basic`, line 502.

**[L5]**

```math
n\in \mathbb N
```

```math
2^{n + 1} = 2^{n} + 2^{n}
```

Lean source · `Init.Data.Nat.Lemmas`, line 1297.

**[L6]**

```math
\text{set }α,\quad a,b\in α
```

```math
a = b\quad\Longrightarrow\quad b = a
```

Lean source · `Init.Prelude`, line 372.

**Theorem 2**

```math
n\in \mathbb N
```

```math
n < 2^{n}
```

**Proof**

We use induction on

```math
n
```

**Base case.**

Apply [L7] to

```math
0
```

```math
0 < \left(0 + 1\right)\qquad\text{[F2.1]}
```

```math
\text{[F2.1]}\; 0 < \left(0 + 1\right)\quad\Longrightarrow\quad 0 < 2^{0}\quad\text{(By definition)}
```

**Induction step.**

**Subproof.**

Fix

```math
k\in \mathbb N
```

Assume

```math
k < 2^{k}
```

```math
k < 2^{k}\quad\Longrightarrow\quad \left(k + 1\right) \le 2^{k}\quad\text{(By definition)}\qquad\text{[F2.2]}
```

By [L3], we obtain:

```math
k < 2^{k}\quad\Longrightarrow\quad 0 < 2^{k}\qquad\text{[F2.3]}
```

By [L4], we obtain:

```math
\text{[F2.3]}\quad\Longrightarrow\quad 2^{k} < 2^{k} + 2^{k}\qquad\text{[F2.4]}
```

By [L8], we obtain:

```math
\text{[F2.2]}\; \left(k + 1\right) \le 2^{k},\quad \text{[F2.4]}\; 2^{k} < 2^{k} + 2^{k}\quad\Longrightarrow\quad \left(k + 1\right) < 2^{k} + 2^{k}\qquad\text{[F2.5]}
```

By substitution using [L5], we obtain:

```math
\text{[F2.5]}\quad\Longrightarrow\quad \left(k + 1\right) < 2^{\left(k + 1\right)}
```

This establishes

```math
\forall k\in \mathbb N,\quad \bigl(k < 2^{k} \Rightarrow \left(k + 1\right) < 2^{\left(k + 1\right)}\bigr)
```

This establishes

```math
n < 2^{n}
```

**Referenced results**

**[L7]**

```math
n\in \mathbb N
```

```math
0 < \left(n + 1\right)
```

Lean source · `Init.Prelude`, line 2076.

**[L8]**

```math
n,m,k\in \mathbb N
```

```math
n \le m,\quad m < k\quad\Longrightarrow\quad n < k
```

Lean source · `Init.Prelude`, line 2155.
