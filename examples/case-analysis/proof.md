**Theorem 1**

$$
R\text{ is a linearly ordered ring},\quad n\in \mathbb N,\quad x\in R
$$

$$
n \ne 0\quad\Longrightarrow\quad 0 < \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i} \Longleftrightarrow \bigl(\operatorname{odd}\left(n\right) \lor 0 < x + 1\bigr)
$$

**Proof**

**Direction 1.**

**Subproof.**

Assume

$$
0 < \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i}
$$

**Subproof.**

Assume

$$
\operatorname{even}\left(n\right)
$$

Assume

$$
x + 1 \le 0
$$

By [L1], we obtain:

$$
x + 1 \le 0\quad\Longrightarrow\quad \begin{cases}\sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i} \le 0 & \text{if } \operatorname{even}\left(n\right) \\ 1 \le \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i} & \text{otherwise}\end{cases}\qquad\text{[F1.1]}
$$

By substitution using [L2], we obtain:

$$
\begin{gathered}\text{[F1.1]}\; \begin{cases}\sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i} \le 0 & \text{if } \operatorname{even}\left(n\right) \\ 1 \le \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i} & \text{otherwise}\end{cases}, \\ \operatorname{even}\left(n\right) \\ \Longrightarrow\quad \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i} \le 0\end{gathered}\qquad\text{[F1.2]}
$$

By [L3], we obtain:

$$
0 < \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i},\quad \text{[F1.2]}\; \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i} \le 0\quad\Longrightarrow\quad \bot
$$

By definition, this establishes

$$
\operatorname{even}\left(n\right) \Rightarrow \neg\bigl(x + 1 \le 0\bigr)
$$

By substitution using [L4], [L5], [L6], we obtain:

$$
\operatorname{even}\left(n\right) \Rightarrow \neg\bigl(x + 1 \le 0\bigr)\quad\Longrightarrow\quad \operatorname{odd}\left(n\right) \lor 0 < x + 1
$$

This establishes

$$
0 < \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i} \Rightarrow \bigl(\operatorname{odd}\left(n\right) \lor 0 < x + 1\bigr)
$$

**Direction 2.**

**Subproof.**

Assume

$$
\operatorname{odd}\left(n\right) \lor 0 < x + 1
$$

We distinguish the following cases.

The alternatives follow from

$$
\operatorname{odd}\left(n\right) \lor 0 < x + 1
$$

**Case 1.**

$$
\operatorname{odd}\left(n\right)
$$

By [L7], we obtain:

$$
\operatorname{odd}\left(n\right)\quad\Longrightarrow\quad 0 < \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i}
$$

**Case 2.**

$$
0 < x + 1
$$

By [L8], we obtain:

$$
0 < x + 1,\quad n \ne 0\quad\Longrightarrow\quad 0 < \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i}
$$

The cases establish

$$
0 < \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i}
$$

This establishes

$$
\bigl(\operatorname{odd}\left(n\right) \lor 0 < x + 1\bigr) \Rightarrow 0 < \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i}
$$

The two directions establish the equivalence.

**Referenced results**

**[L1]**

$$
R\text{ is a partially ordered ring},\quad x\in R,\quad n\in \mathbb N
$$

$$
x + 1 \le 0\quad\Longrightarrow\quad \begin{cases}\sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i} \le 0 & \text{if } \operatorname{even}\left(n\right) \\ 1 \le \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i} & \text{otherwise}\end{cases}
$$

Lean source · `Mathlib.Algebra.Order.Ring.GeomSum`, line 45.

**[L2]**

$$
\begin{gathered}
c\colon \text{proposition},\quad c\text{ is decidable},\quad \text{set }α, \\
t,e\in α
\end{gathered}
$$

$$
c\quad\Longrightarrow\quad \begin{cases}t & \text{if } c \\ e & \text{otherwise}\end{cases} = t
$$

Lean source · `Init.Core`, line 1172.

**[L3]**

$$
α\text{ is a preordered set},\quad a,b\in α
$$

$$
a < b\quad\Longrightarrow\quad \neg\bigl(b \le a\bigr)
$$

Lean source · `Mathlib.Order.Defs.PartialOrder`, line 83.

**[L4]**

$$
a,b\colon \text{proposition}
$$

$$
\bigl(a \lor b\bigr) \Longleftrightarrow \bigl(\neg\bigl(a\bigr) \Rightarrow b\bigr)
$$

Lean source · `Init.Classical`, line 179.

**[L5]**

$$
n\in \mathbb N
$$

$$
\neg\bigl(\operatorname{odd}\left(n\right)\bigr) \Longleftrightarrow \operatorname{even}\left(n\right)
$$

Lean source · `Mathlib.Algebra.Ring.Parity`, line 275.

**[L6]**

$$
α\text{ is a linearly ordered set},\quad a,b\in α
$$

$$
\neg\bigl(a \le b\bigr) \Longleftrightarrow b < a
$$

Lean source · `Mathlib.Order.Defs.LinearOrder`, line 118.

**[L7]**

$$
R\text{ is a linearly ordered ring},\quad n\in \mathbb N,\quad x\in R
$$

$$
\operatorname{odd}\left(n\right)\quad\Longrightarrow\quad 0 < \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i}
$$

Lean source · `Mathlib.Algebra.Order.Ring.GeomSum`, line 105.

**[L8]**

$$
R\text{ is a linearly ordered ring},\quad n\in \mathbb N,\quad x\in R
$$

$$
0 < x + 1,\quad n \ne 0\quad\Longrightarrow\quad 0 < \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i}
$$

Lean source · `Mathlib.Algebra.Order.Ring.GeomSum`, line 97.

**Theorem 2**

$$
R\text{ is a linearly ordered ring},\quad n\in \mathbb N,\quad x\in R
$$

$$
x \ne -1,\quad n \ne 0\quad\Longrightarrow\quad \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i} \ne 0
$$

**Proof**

We distinguish the following cases for

$$
n
$$

**Case 1.**

**Subproof.**

Assume

$$
0 \ne 0
$$

$$
0 = 0\quad\text{(By reflexivity)}\qquad\text{[F2.1]}
$$

$$
0 \ne 0,\quad \text{[F2.1]}\; 0 = 0\quad\Longrightarrow\quad \bot\quad\text{(By applying the hypothesis)}\qquad\text{[F2.2]}
$$

$$
\text{[F2.2]}\; \bot\quad\Longrightarrow\quad \sum_{i \in \bigl([0,0)\cap\mathbb N\bigr)} x^{i} \ne 0\quad\text{(From a contradiction)}
$$

This establishes

$$
0 \ne 0 \Rightarrow \sum_{i \in \bigl([0,0)\cap\mathbb N\bigr)} x^{i} \ne 0
$$

**Case 2.**

**Subproof.**

Fix

$$
n_{1}\in \mathbb N
$$

Assume

$$
n_{1} + 1 \ne 0
$$

We distinguish the following cases for

$$
n_{1}
$$

**Case 2.1.**

**Subproof.**

Assume

$$
0 + 1 \ne 0
$$

$$
R\text{ is a ring}\quad\Longrightarrow\quad x^{0} = 1
$$

By simplification using [L9], [L10], [L11], [L12], we obtain:

$$
x^{0} = 1\quad\Longrightarrow\quad \sum_{i \in \bigl([0,0 + 1)\cap\mathbb N\bigr)} x^{i} \ne 0
$$

This establishes

$$
0 + 1 \ne 0 \Rightarrow \sum_{i \in \bigl([0,0 + 1)\cap\mathbb N\bigr)} x^{i} \ne 0
$$

**Case 2.2.**

**Subproof.**

Fix

$$
n_{2}\in \mathbb N
$$

Assume

$$
n_{2} + 1 + 1 \ne 0
$$

By substitution using [L13], [L14], we obtain:

$$
x \ne -1\quad\Longrightarrow\quad x + 1 \ne 0\qquad\text{[F2.3]}
$$

By [L15], we obtain:

$$
\text{[F2.3]}\quad\Longrightarrow\quad x + 1 < 0 \lor 0 < x + 1
$$

We distinguish the following cases.

The alternatives follow from

$$
x + 1 < 0 \lor 0 < x + 1
$$

**Case 2.2.1.**

$$
x + 1 < 0
$$

By [L16], we obtain:

$$
1 < \left(\left(n_{2} + 1\right) + 1\right)\qquad\text{[F2.4]}
$$

By [L17], we obtain:

$$
x + 1 < 0,\quad \text{[F2.4]}\; 1 < \left(\left(n_{2} + 1\right) + 1\right)\quad\Longrightarrow\quad \begin{cases}\sum_{i \in \bigl([0,\left(\left(n_{2} + 1\right) + 1\right))\cap\mathbb N\bigr)} x^{i} < 0 & \text{if } \operatorname{even}\left(\left(\left(n_{2} + 1\right) + 1\right)\right) \\ 1 < \sum_{i \in \bigl([0,\left(\left(n_{2} + 1\right) + 1\right))\cap\mathbb N\bigr)} x^{i} & \text{otherwise}\end{cases}\qquad\text{[F2.5]}
$$

We distinguish the following cases.

**Case 2.2.1.1.**

$$
\operatorname{even}\left(\left(\left(n_{2} + 1\right) + 1\right)\right)
$$

By substitution using [L2], we obtain:

$$
\begin{gathered}\text{[F2.5]}\; \begin{cases}\sum_{i \in \bigl([0,\left(\left(n_{2} + 1\right) + 1\right))\cap\mathbb N\bigr)} x^{i} < 0 & \text{if } \operatorname{even}\left(\left(\left(n_{2} + 1\right) + 1\right)\right) \\ 1 < \sum_{i \in \bigl([0,\left(\left(n_{2} + 1\right) + 1\right))\cap\mathbb N\bigr)} x^{i} & \text{otherwise}\end{cases}, \\ \operatorname{even}\left(\left(\left(n_{2} + 1\right) + 1\right)\right) \\ \Longrightarrow\quad \sum_{i \in \bigl([0,\left(\left(n_{2} + 1\right) + 1\right))\cap\mathbb N\bigr)} x^{i} < 0\end{gathered}\qquad\text{[F2.6]}
$$

By [L18], we obtain:

$$
\text{[F2.6]}\quad\Longrightarrow\quad \sum_{i \in \bigl([0,\left(\left(n_{2} + 1\right) + 1\right))\cap\mathbb N\bigr)} x^{i} \ne 0\qquad\text{[F2.7]}
$$

$$
\text{[F2.7]}\; \sum_{i \in \bigl([0,\left(\left(n_{2} + 1\right) + 1\right))\cap\mathbb N\bigr)} x^{i} \ne 0\quad\Longrightarrow\quad \sum_{i \in \bigl([0,n_{2} + 1 + 1)\cap\mathbb N\bigr)} x^{i} \ne 0\quad\text{(By definition)}
$$

**Case 2.2.1.2.**

$$
\neg\bigl(\operatorname{even}\left(\left(\left(n_{2} + 1\right) + 1\right)\right)\bigr)
$$

By [L19], we obtain:

$$
0 < 1\qquad\text{[F2.8]}
$$

By substitution using [L20], we obtain:

$$
\begin{gathered}\text{[F2.5]}\; \begin{cases}\sum_{i \in \bigl([0,\left(\left(n_{2} + 1\right) + 1\right))\cap\mathbb N\bigr)} x^{i} < 0 & \text{if } \operatorname{even}\left(\left(\left(n_{2} + 1\right) + 1\right)\right) \\ 1 < \sum_{i \in \bigl([0,\left(\left(n_{2} + 1\right) + 1\right))\cap\mathbb N\bigr)} x^{i} & \text{otherwise}\end{cases}, \\ \neg\bigl(\operatorname{even}\left(\left(\left(n_{2} + 1\right) + 1\right)\right)\bigr) \\ \Longrightarrow\quad 1 < \sum_{i \in \bigl([0,\left(\left(n_{2} + 1\right) + 1\right))\cap\mathbb N\bigr)} x^{i}\end{gathered}\qquad\text{[F2.9]}
$$

By [L21], we obtain:

$$
\text{[F2.8]},\quad \text{[F2.9]}\quad\Longrightarrow\quad 0 < \sum_{i \in \bigl([0,\left(\left(n_{2} + 1\right) + 1\right))\cap\mathbb N\bigr)} x^{i}\qquad\text{[F2.10]}
$$

By [L22], we obtain:

$$
\text{[F2.10]}\quad\Longrightarrow\quad \sum_{i \in \bigl([0,\left(\left(n_{2} + 1\right) + 1\right))\cap\mathbb N\bigr)} x^{i} \ne 0\qquad\text{[F2.11]}
$$

$$
\text{[F2.11]}\; \sum_{i \in \bigl([0,\left(\left(n_{2} + 1\right) + 1\right))\cap\mathbb N\bigr)} x^{i} \ne 0\quad\Longrightarrow\quad \sum_{i \in \bigl([0,n_{2} + 1 + 1)\cap\mathbb N\bigr)} x^{i} \ne 0\quad\text{(By definition)}
$$

The cases establish

$$
\sum_{i \in \bigl([0,n_{2} + 1 + 1)\cap\mathbb N\bigr)} x^{i} \ne 0
$$

**Case 2.2.2.**

$$
0 < x + 1
$$

Apply [L23] to

$$
\left(n_{2} + 1\right)
$$

$$
\left(\left(n_{2} + 1\right) + 1\right) \ne 0\qquad\text{[F2.12]}
$$

By [L8], we obtain:

$$
0 < x + 1,\quad \text{[F2.12]}\; \left(\left(n_{2} + 1\right) + 1\right) \ne 0\quad\Longrightarrow\quad 0 < \sum_{i \in \bigl([0,\left(\left(n_{2} + 1\right) + 1\right))\cap\mathbb N\bigr)} x^{i}\qquad\text{[F2.13]}
$$

By [L22], we obtain:

$$
\text{[F2.13]}\quad\Longrightarrow\quad \sum_{i \in \bigl([0,\left(\left(n_{2} + 1\right) + 1\right))\cap\mathbb N\bigr)} x^{i} \ne 0\qquad\text{[F2.14]}
$$

$$
\text{[F2.14]}\; \sum_{i \in \bigl([0,\left(\left(n_{2} + 1\right) + 1\right))\cap\mathbb N\bigr)} x^{i} \ne 0\quad\Longrightarrow\quad \sum_{i \in \bigl([0,n_{2} + 1 + 1)\cap\mathbb N\bigr)} x^{i} \ne 0\quad\text{(By definition)}
$$

The cases establish

$$
\sum_{i \in \bigl([0,n_{2} + 1 + 1)\cap\mathbb N\bigr)} x^{i} \ne 0
$$

This establishes

$$
\forall n_{2}\in \mathbb N,\quad \bigl(n_{2} + 1 + 1 \ne 0 \Rightarrow \sum_{i \in \bigl([0,n_{2} + 1 + 1)\cap\mathbb N\bigr)} x^{i} \ne 0\bigr)
$$

This establishes

$$
n_{1} + 1 \ne 0 \Rightarrow \sum_{i \in \bigl([0,n_{1} + 1)\cap\mathbb N\bigr)} x^{i} \ne 0
$$

$$
n_{1} + 1 \ne 0 \Rightarrow \sum_{i \in \bigl([0,n_{1} + 1)\cap\mathbb N\bigr)} x^{i} \ne 0,\quad n_{1} + 1 \ne 0\quad\Longrightarrow\quad \sum_{i \in \bigl([0,n_{1} + 1)\cap\mathbb N\bigr)} x^{i} \ne 0\quad\text{(By applying the implication)}
$$

This establishes

$$
\forall n_{1}\in \mathbb N,\quad \bigl(n_{1} + 1 \ne 0 \Rightarrow \sum_{i \in \bigl([0,n_{1} + 1)\cap\mathbb N\bigr)} x^{i} \ne 0\bigr)
$$

This establishes

$$
n \ne 0 \Rightarrow \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i} \ne 0
$$

$$
n \ne 0 \Rightarrow \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i} \ne 0,\quad n \ne 0\quad\Longrightarrow\quad \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i} \ne 0\quad\text{(By applying the implication)}
$$

**Referenced results**

**[L9]**

$$
\begin{gathered}
\text{set }ι,\quad M\text{ is a commutative additive monoid},\quad f\colon ι \to M, \\
a\in ι
\end{gathered}
$$

$$
\sum_{x \in \left\{a\right\}} f\left(x\right) = f\left(a\right)
$$

Lean source · `Mathlib.Algebra.BigOperators.Group.Finset.Basic`, line 74.

**[L10]**

$$
0,1\in α\text{ are distinguished},\quad 1 \ne 0
$$

$$
\left(1 = 0\right) = \bot
$$

**[L11]**

$$
\neg\bigl(\bot\bigr) = \top
$$

Lean source · `Init.SimpLemmas`, line 298.

**[L12]**

$$
M\text{ is a set with addition and an additive identity},\quad a\in M
$$

$$
0 + a = a
$$

Lean source · `Mathlib.Algebra.Group.Monoid`, line 90.

**[L13]**

$$
\text{set }α,\quad a,b\in α
$$

$$
\left(a \ne b\right) = \neg\bigl(a = b\bigr)
$$

**[L14]**

$$
G\text{ is an additive group},\quad a,b\in G
$$

$$
a = -b \Longleftrightarrow a + b = 0
$$

Lean source · `Mathlib.Algebra.Group.Basic`, line 664.

**[L15]**

$$
α\text{ is a linearly ordered set},\quad a,b\in α
$$

$$
a \ne b\quad\Longrightarrow\quad a < b \lor b < a
$$

Lean source · `Mathlib.Order.Basic`, line 326.

**[L16]**

$$
n\in \mathbb N
$$

$$
1 < \left(\left(n + 1\right) + 1\right)
$$

Lean source · `Init.Data.Nat.Lemmas`, line 126.

**[L17]**

$$
\begin{gathered}
R\text{ is a ring},\quad R\text{ is a partially ordered set}, \\
R\text{ has order-preserving and order-reflecting addition, strictly increasing multiplication by positives, and zero below one}, \\
n\in \mathbb N,\quad x\in R
\end{gathered}
$$

$$
x + 1 < 0,\quad 1 < n\quad\Longrightarrow\quad \begin{cases}\sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i} < 0 & \text{if } \operatorname{even}\left(n\right) \\ 1 < \sum_{i \in \bigl([0,n)\cap\mathbb N\bigr)} x^{i} & \text{otherwise}\end{cases}
$$

Lean source · `Mathlib.Algebra.Order.Ring.GeomSum`, line 76.

**[L18]**

$$
α\text{ is a preordered set},\quad a,b\in α
$$

$$
a < b\quad\Longrightarrow\quad a \ne b
$$

Lean source · `Mathlib.Order.Basic`, line 135.

**[L19]**

$$
\begin{gathered}
0,1\in α\text{ are distinguished},\quad α\text{ is a partially ordered set},\quad 0\le 1\text{ in }α, \\
1 \ne 0
\end{gathered}
$$

$$
0 < 1
$$

Lean source · `Mathlib.Algebra.Order.ZeroLEOne`, line 52.

**[L20]**

$$
\begin{gathered}
c\colon \text{proposition},\quad c\text{ is decidable},\quad \text{set }α, \\
t,e\in α
\end{gathered}
$$

$$
\neg\bigl(c\bigr)\quad\Longrightarrow\quad \begin{cases}t & \text{if } c \\ e & \text{otherwise}\end{cases} = e
$$

Lean source · `Init.Core`, line 1181.

**[L21]**

$$
α\text{ is a preordered set},\quad a,b,c\in α
$$

$$
a < b,\quad b < c\quad\Longrightarrow\quad a < c
$$

Lean source · `Mathlib.Order.Basic`, line 126.

**[L22]**

$$
α\text{ is a preordered set},\quad a,b\in α
$$

$$
b < a\quad\Longrightarrow\quad a \ne b
$$

Lean source · `Mathlib.Order.Basic`, line 135.

**[L23]**

$$
n\in \mathbb N
$$

$$
\left(n + 1\right) \ne 0
$$

Lean source · `Init.Data.Nat.Basic`, line 739.
