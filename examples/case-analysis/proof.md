**Theorem 1**

```math
R\text{ is a linearly ordered ring},\quad n\in \mathbb N,\quad x\in R
```

```math
n \ne 0\quad\Longrightarrow\quad 0 < \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i} \Longleftrightarrow \bigl(\mathop{\mathrm{odd}}\nolimits\left(n\right) \lor 0 < x + 1\bigr)
```

**Proof**

**Direction 1.**

**Subproof.**

Assume

```math
0 < \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i}
```

**Subproof.**

Assume

```math
\mathop{\mathrm{even}}\nolimits\left(n\right)
```

Assume

```math
x + 1 \le 0
```

By [L1], we obtain:

```math
x + 1 \le 0\quad\Longrightarrow\quad \begin{cases}\sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i} \le 0 & \text{if } \mathop{\mathrm{even}}\nolimits\left(n\right) \\ 1 \le \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i} & \text{otherwise}\end{cases}\qquad\text{[F1.1]}
```

By substitution using [L2], we obtain:

```math
\begin{gathered}\text{[F1.1]}\; \begin{cases}\sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i} \le 0 & \text{if } \mathop{\mathrm{even}}\nolimits\left(n\right) \\ 1 \le \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i} & \text{otherwise}\end{cases}, \\ \mathop{\mathrm{even}}\nolimits\left(n\right) \\ \Longrightarrow\quad \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i} \le 0\end{gathered}\qquad\text{[F1.2]}
```

By [L3], we obtain:

```math
0 < \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i},\quad \text{[F1.2]}\; \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i} \le 0\quad\Longrightarrow\quad \bot
```

By definition, this establishes

```math
\mathop{\mathrm{even}}\nolimits\left(n\right) \Rightarrow \neg\bigl(x + 1 \le 0\bigr)
```

By substitution using [L4], [L5], [L6], we obtain:

```math
\mathop{\mathrm{even}}\nolimits\left(n\right) \Rightarrow \neg\bigl(x + 1 \le 0\bigr)\quad\Longrightarrow\quad \mathop{\mathrm{odd}}\nolimits\left(n\right) \lor 0 < x + 1
```

This establishes

```math
0 < \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i} \Rightarrow \bigl(\mathop{\mathrm{odd}}\nolimits\left(n\right) \lor 0 < x + 1\bigr)
```

**Direction 2.**

**Subproof.**

Assume

```math
\mathop{\mathrm{odd}}\nolimits\left(n\right) \lor 0 < x + 1
```

We distinguish the following cases.

The alternatives follow from

```math
\mathop{\mathrm{odd}}\nolimits\left(n\right) \lor 0 < x + 1
```

**Case 1.**

```math
\mathop{\mathrm{odd}}\nolimits\left(n\right)
```

By [L7], we obtain:

```math
\mathop{\mathrm{odd}}\nolimits\left(n\right)\quad\Longrightarrow\quad 0 < \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i}
```

**Case 2.**

```math
0 < x + 1
```

By [L8], we obtain:

```math
0 < x + 1,\quad n \ne 0\quad\Longrightarrow\quad 0 < \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i}
```

The cases establish

```math
0 < \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i}
```

This establishes

```math
\bigl(\mathop{\mathrm{odd}}\nolimits\left(n\right) \lor 0 < x + 1\bigr) \Rightarrow 0 < \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i}
```

The two directions establish the equivalence.

**Referenced results**

**[L1]**

```math
R\text{ is a partially ordered ring},\quad x\in R,\quad n\in \mathbb N
```

```math
x + 1 \le 0\quad\Longrightarrow\quad \begin{cases}\sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i} \le 0 & \text{if } \mathop{\mathrm{even}}\nolimits\left(n\right) \\ 1 \le \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i} & \text{otherwise}\end{cases}
```

Lean source · `Mathlib.Algebra.Order.Ring.GeomSum`, line 45.

**[L2]**

```math
\begin{gathered}
c\colon \text{proposition},\quad c\text{ is decidable},\quad \text{set }α,
\\ t,e\in α
\end{gathered}
```

```math
c\quad\Longrightarrow\quad \begin{cases}t & \text{if } c \\ e & \text{otherwise}\end{cases} = t
```

Lean source · `Init.Core`, line 1172.

**[L3]**

```math
α\text{ is a preordered set},\quad a,b\in α
```

```math
a < b\quad\Longrightarrow\quad \neg\bigl(b \le a\bigr)
```

Lean source · `Mathlib.Order.Defs.PartialOrder`, line 83.

**[L4]**

```math
a,b\colon \text{proposition}
```

```math
\bigl(a \lor b\bigr) \Longleftrightarrow \bigl(\neg\bigl(a\bigr) \Rightarrow b\bigr)
```

Lean source · `Init.Classical`, line 179.

**[L5]**

```math
n\in \mathbb N
```

```math
\neg\bigl(\mathop{\mathrm{odd}}\nolimits\left(n\right)\bigr) \Longleftrightarrow \mathop{\mathrm{even}}\nolimits\left(n\right)
```

Lean source · `Mathlib.Algebra.Ring.Parity`, line 275.

**[L6]**

```math
α\text{ is a linearly ordered set},\quad a,b\in α
```

```math
\neg\bigl(a \le b\bigr) \Longleftrightarrow b < a
```

Lean source · `Mathlib.Order.Defs.LinearOrder`, line 118.

**[L7]**

```math
R\text{ is a linearly ordered ring},\quad n\in \mathbb N,\quad x\in R
```

```math
\mathop{\mathrm{odd}}\nolimits\left(n\right)\quad\Longrightarrow\quad 0 < \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i}
```

Lean source · `Mathlib.Algebra.Order.Ring.GeomSum`, line 105.

**[L8]**

```math
R\text{ is a linearly ordered ring},\quad n\in \mathbb N,\quad x\in R
```

```math
0 < x + 1,\quad n \ne 0\quad\Longrightarrow\quad 0 < \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i}
```

Lean source · `Mathlib.Algebra.Order.Ring.GeomSum`, line 97.

**Theorem 2**

```math
R\text{ is a linearly ordered ring},\quad n\in \mathbb N,\quad x\in R
```

```math
x \ne -1,\quad n \ne 0\quad\Longrightarrow\quad \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i} \ne 0
```

**Proof**

We distinguish the following cases for

```math
n
```

**Case 1.**

**Subproof.**

Assume

```math
0 \ne 0
```

```math
0 = 0\quad\text{(By reflexivity)}\qquad\text{[F2.1]}
```

```math
0 \ne 0,\quad \text{[F2.1]}\; 0 = 0\quad\Longrightarrow\quad \bot\quad\text{(By applying the hypothesis)}\qquad\text{[F2.2]}
```

```math
\text{[F2.2]}\; \bot\quad\Longrightarrow\quad \sum_{i \in \bigl([0,0)\cap\mathbb N\bigr)} x^{i} \ne 0\quad\text{(From a contradiction)}
```

This establishes

```math
0 \ne 0 \Rightarrow \sum_{i \in \bigl([0,0)\cap\mathbb N\bigr)} x^{i} \ne 0
```

**Case 2.**

**Subproof.**

Fix

```math
n_{1}\in \mathbb N
```

Assume

```math
n_{1} + 1 \ne 0
```

We distinguish the following cases for

```math
n_{1}
```

**Case 2.1.**

**Subproof.**

Assume

```math
0 + 1 \ne 0
```

```math
R\text{ is a ring}\quad\Longrightarrow\quad x^{0} = 1
```

By simplification using [L9], [L10], [L11], [L12], we obtain:

```math
x^{0} = 1\quad\Longrightarrow\quad \sum_{i \in \bigl([0,0 + 1)\cap\mathbb N\bigr)} x^{i} \ne 0
```

This establishes

```math
0 + 1 \ne 0 \Rightarrow \sum_{i \in \bigl([0,0 + 1)\cap\mathbb N\bigr)} x^{i} \ne 0
```

**Case 2.2.**

**Subproof.**

Fix

```math
n_{2}\in \mathbb N
```

Assume

```math
n_{2} + 1 + 1 \ne 0
```

By substitution using [L13], [L14], we obtain:

```math
x \ne -1\quad\Longrightarrow\quad x + 1 \ne 0\qquad\text{[F2.3]}
```

By [L15], we obtain:

```math
\text{[F2.3]}\quad\Longrightarrow\quad x + 1 < 0 \lor 0 < x + 1
```

We distinguish the following cases.

The alternatives follow from

```math
x + 1 < 0 \lor 0 < x + 1
```

**Case 2.2.1.**

```math
x + 1 < 0
```

By [L16], we obtain:

```math
1 < \left(\left(n_{2} + 1\right) + 1\right)\qquad\text{[F2.4]}
```

By [L17], we obtain:

```math
x + 1 < 0,\quad \text{[F2.4]}\; 1 < \left(\left(n_{2} + 1\right) + 1\right)\quad\Longrightarrow\quad \begin{cases}\sum_{i \in \bigl([0,\left(\left(n_{2} + 1\right) + 1\right))\cap\mathbb N\bigr)} x^{i} < 0 & \text{if } \mathop{\mathrm{even}}\nolimits\left(\left(\left(n_{2} + 1\right) + 1\right)\right) \\ 1 < \sum_{i \in \bigl([0,\left(\left(n_{2} + 1\right) + 1\right))\cap\mathbb N\bigr)} x^{i} & \text{otherwise}\end{cases}\qquad\text{[F2.5]}
```

We distinguish the following cases.

**Case 2.2.1.1.**

```math
\mathop{\mathrm{even}}\nolimits\left(\left(\left(n_{2} + 1\right) + 1\right)\right)
```

By substitution using [L2], we obtain:

```math
\begin{gathered}\text{[F2.5]}\; \begin{cases}\sum_{i \in \bigl([0,\left(\left(n_{2} + 1\right) + 1\right))\cap\mathbb N\bigr)} x^{i} < 0 & \text{if } \mathop{\mathrm{even}}\nolimits\left(\left(\left(n_{2} + 1\right) + 1\right)\right) \\ 1 < \sum_{i \in \bigl([0,\left(\left(n_{2} + 1\right) + 1\right))\cap\mathbb N\bigr)} x^{i} & \text{otherwise}\end{cases}, \\ \mathop{\mathrm{even}}\nolimits\left(\left(\left(n_{2} + 1\right) + 1\right)\right) \\ \Longrightarrow\quad \sum_{i \in \bigl([0,\left(\left(n_{2} + 1\right) + 1\right))\cap\mathbb N\bigr)} x^{i} < 0\end{gathered}\qquad\text{[F2.6]}
```

By [L18], we obtain:

```math
\text{[F2.6]}\quad\Longrightarrow\quad \sum_{i \in \bigl([0,\left(\left(n_{2} + 1\right) + 1\right))\cap\mathbb N\bigr)} x^{i} \ne 0\qquad\text{[F2.7]}
```

```math
\text{[F2.7]}\; \sum_{i \in \bigl([0,\left(\left(n_{2} + 1\right) + 1\right))\cap\mathbb N\bigr)} x^{i} \ne 0\quad\Longrightarrow\quad \sum_{i \in \bigl([0,n_{2} + 1 + 1)\cap\mathbb N\bigr)} x^{i} \ne 0\quad\text{(By definition)}
```

**Case 2.2.1.2.**

```math
\neg\bigl(\mathop{\mathrm{even}}\nolimits\left(\left(\left(n_{2} + 1\right) + 1\right)\right)\bigr)
```

By [L19], we obtain:

```math
0 < 1\qquad\text{[F2.8]}
```

By substitution using [L20], we obtain:

```math
\begin{gathered}\text{[F2.5]}\; \begin{cases}\sum_{i \in \bigl([0,\left(\left(n_{2} + 1\right) + 1\right))\cap\mathbb N\bigr)} x^{i} < 0 & \text{if } \mathop{\mathrm{even}}\nolimits\left(\left(\left(n_{2} + 1\right) + 1\right)\right) \\ 1 < \sum_{i \in \bigl([0,\left(\left(n_{2} + 1\right) + 1\right))\cap\mathbb N\bigr)} x^{i} & \text{otherwise}\end{cases}, \\ \neg\bigl(\mathop{\mathrm{even}}\nolimits\left(\left(\left(n_{2} + 1\right) + 1\right)\right)\bigr) \\ \Longrightarrow\quad 1 < \sum_{i \in \bigl([0,\left(\left(n_{2} + 1\right) + 1\right))\cap\mathbb N\bigr)} x^{i}\end{gathered}\qquad\text{[F2.9]}
```

By [L21], we obtain:

```math
\text{[F2.8]},\quad \text{[F2.9]}\quad\Longrightarrow\quad 0 < \sum_{i \in \bigl([0,\left(\left(n_{2} + 1\right) + 1\right))\cap\mathbb N\bigr)} x^{i}\qquad\text{[F2.10]}
```

By [L22], we obtain:

```math
\text{[F2.10]}\quad\Longrightarrow\quad \sum_{i \in \bigl([0,\left(\left(n_{2} + 1\right) + 1\right))\cap\mathbb N\bigr)} x^{i} \ne 0\qquad\text{[F2.11]}
```

```math
\text{[F2.11]}\; \sum_{i \in \bigl([0,\left(\left(n_{2} + 1\right) + 1\right))\cap\mathbb N\bigr)} x^{i} \ne 0\quad\Longrightarrow\quad \sum_{i \in \bigl([0,n_{2} + 1 + 1)\cap\mathbb N\bigr)} x^{i} \ne 0\quad\text{(By definition)}
```

The cases establish

```math
\sum_{i \in \bigl([0,n_{2} + 1 + 1)\cap\mathbb N\bigr)} x^{i} \ne 0
```

**Case 2.2.2.**

```math
0 < x + 1
```

Apply [L23] to

```math
\left(n_{2} + 1\right)
```

```math
\left(\left(n_{2} + 1\right) + 1\right) \ne 0\qquad\text{[F2.12]}
```

By [L8], we obtain:

```math
0 < x + 1,\quad \text{[F2.12]}\; \left(\left(n_{2} + 1\right) + 1\right) \ne 0\quad\Longrightarrow\quad 0 < \sum_{i \in \bigl([0,\left(\left(n_{2} + 1\right) + 1\right))\cap\mathbb N\bigr)} x^{i}\qquad\text{[F2.13]}
```

By [L22], we obtain:

```math
\text{[F2.13]}\quad\Longrightarrow\quad \sum_{i \in \bigl([0,\left(\left(n_{2} + 1\right) + 1\right))\cap\mathbb N\bigr)} x^{i} \ne 0\qquad\text{[F2.14]}
```

```math
\text{[F2.14]}\; \sum_{i \in \bigl([0,\left(\left(n_{2} + 1\right) + 1\right))\cap\mathbb N\bigr)} x^{i} \ne 0\quad\Longrightarrow\quad \sum_{i \in \bigl([0,n_{2} + 1 + 1)\cap\mathbb N\bigr)} x^{i} \ne 0\quad\text{(By definition)}
```

The cases establish

```math
\sum_{i \in \bigl([0,n_{2} + 1 + 1)\cap\mathbb N\bigr)} x^{i} \ne 0
```

This establishes

```math
\forall n_{2}\in \mathbb N,\quad \bigl(n_{2} + 1 + 1 \ne 0 \Rightarrow \sum_{i \in \bigl([0,n_{2} + 1 + 1)\cap\mathbb N\bigr)} x^{i} \ne 0\bigr)
```

This establishes

```math
n_{1} + 1 \ne 0 \Rightarrow \sum_{i \in \bigl([0,n_{1} + 1)\cap\mathbb N\bigr)} x^{i} \ne 0
```

```math
n_{1} + 1 \ne 0 \Rightarrow \sum_{i \in \bigl([0,n_{1} + 1)\cap\mathbb N\bigr)} x^{i} \ne 0,\quad n_{1} + 1 \ne 0\quad\Longrightarrow\quad \sum_{i \in \bigl([0,n_{1} + 1)\cap\mathbb N\bigr)} x^{i} \ne 0\quad\text{(By applying the implication)}
```

This establishes

```math
\forall n_{1}\in \mathbb N,\quad \bigl(n_{1} + 1 \ne 0 \Rightarrow \sum_{i \in \bigl([0,n_{1} + 1)\cap\mathbb N\bigr)} x^{i} \ne 0\bigr)
```

This establishes

```math
n \ne 0 \Rightarrow \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i} \ne 0
```

```math
n \ne 0 \Rightarrow \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i} \ne 0,\quad n \ne 0\quad\Longrightarrow\quad \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i} \ne 0\quad\text{(By applying the implication)}
```

**Referenced results**

**[L9]**

```math
\begin{gathered}
\text{set }ι,\quad M\text{ is a commutative additive monoid},\quad f\colon ι \to M,
\\ a\in ι
\end{gathered}
```

```math
\sum_{x \in \left\{a\right\}} f\left(x\right) = f\left(a\right)
```

Lean source · `Mathlib.Algebra.BigOperators.Group.Finset.Basic`, line 74.

**[L10]**

```math
0,1\in α\text{ are distinguished},\quad 1 \ne 0
```

```math
\left(1 = 0\right) = \bot
```

**[L11]**

```math
\neg\bigl(\bot\bigr) = \top
```

Lean source · `Init.SimpLemmas`, line 298.

**[L12]**

```math
M\text{ is a set with addition and an additive identity},\quad a\in M
```

```math
0 + a = a
```

Lean source · `Mathlib.Algebra.Group.Monoid`, line 90.

**[L13]**

```math
\text{set }α,\quad a,b\in α
```

```math
\left(a \ne b\right) = \neg\bigl(a = b\bigr)
```

**[L14]**

```math
G\text{ is an additive group},\quad a,b\in G
```

```math
a = -b \Longleftrightarrow a + b = 0
```

Lean source · `Mathlib.Algebra.Group.Basic`, line 664.

**[L15]**

```math
α\text{ is a linearly ordered set},\quad a,b\in α
```

```math
a \ne b\quad\Longrightarrow\quad a < b \lor b < a
```

Lean source · `Mathlib.Order.Basic`, line 326.

**[L16]**

```math
n\in \mathbb N
```

```math
1 < \left(\left(n + 1\right) + 1\right)
```

Lean source · `Init.Data.Nat.Lemmas`, line 126.

**[L17]**

```math
\begin{gathered}
R\text{ is a ring},\quad R\text{ is a partially ordered set},
\\ R\text{ has order-preserving and order-reflecting addition, strictly increasing multiplication by positives, and zero below one},
\\ n\in \mathbb N,\quad x\in R
\end{gathered}
```

```math
x + 1 < 0,\quad 1 < n\quad\Longrightarrow\quad \begin{cases}\sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i} < 0 & \text{if } \mathop{\mathrm{even}}\nolimits\left(n\right) \\ 1 < \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i} & \text{otherwise}\end{cases}
```

Lean source · `Mathlib.Algebra.Order.Ring.GeomSum`, line 76.

**[L18]**

```math
α\text{ is a preordered set},\quad a,b\in α
```

```math
a < b\quad\Longrightarrow\quad a \ne b
```

Lean source · `Mathlib.Order.Basic`, line 135.

**[L19]**

```math
\begin{gathered}
0,1\in α\text{ are distinguished},\quad α\text{ is a partially ordered set},\quad 0\le 1\text{ in }α,
\\ 1 \ne 0
\end{gathered}
```

```math
0 < 1
```

Lean source · `Mathlib.Algebra.Order.ZeroLEOne`, line 52.

**[L20]**

```math
\begin{gathered}
c\colon \text{proposition},\quad c\text{ is decidable},\quad \text{set }α,
\\ t,e\in α
\end{gathered}
```

```math
\neg\bigl(c\bigr)\quad\Longrightarrow\quad \begin{cases}t & \text{if } c \\ e & \text{otherwise}\end{cases} = e
```

Lean source · `Init.Core`, line 1181.

**[L21]**

```math
α\text{ is a preordered set},\quad a,b,c\in α
```

```math
a < b,\quad b < c\quad\Longrightarrow\quad a < c
```

Lean source · `Mathlib.Order.Basic`, line 126.

**[L22]**

```math
α\text{ is a preordered set},\quad a,b\in α
```

```math
b < a\quad\Longrightarrow\quad a \ne b
```

Lean source · `Mathlib.Order.Basic`, line 135.

**[L23]**

```math
n\in \mathbb N
```

```math
\left(n + 1\right) \ne 0
```

Lean source · `Init.Data.Nat.Basic`, line 739.
