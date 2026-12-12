**Theorem 1**

```math
a,b\in \mathbb N
```

```math
2 \mid a,\quad 2 \mid b\quad\Longrightarrow\quad 2 \mid \left(a + b\right)
```

**Proof**

From the existence hypothesis

```math
2 \mid a
```

choose

```math
m\in \mathbb N
```

such that

```math
a = 2 \, m
```

From the existence hypothesis

```math
2 \mid b
```

choose

```math
n\in \mathbb N
```

such that

```math
b = 2 \, n
```

By [L1], we obtain:

```math
2 \, \left(m + n\right) = 2 \, m + 2 \, n
```

By [L2], we obtain:

```math
2 \, \left(m + n\right) = 2 \, m + 2 \, n\quad\Longrightarrow\quad 2 \, m + 2 \, n = 2 \, \left(m + n\right)
```

```math
2 \, m + 2 \, n = 2 \, \left(m + n\right),\quad a = 2 \, m,\quad b = 2 \, n\quad\Longrightarrow\quad a + b = 2 \, \left(m + n\right)\quad\text{(By substitution)}
```

```math
\text{Witness}\quad m + n\in \mathbb N
```

```math
a + b = 2 \, \left(m + n\right)\quad\Longrightarrow\quad \exists c\in \mathbb N,\quad \bigl(a + b = 2 \, c\bigr)
```

```math
\exists c\in \mathbb N,\quad \bigl(a + b = 2 \, c\bigr)\quad\Longrightarrow\quad 2 \mid \left(a + b\right)\quad\text{(By definition)}
```

For any such witness we have

```math
2 \mid \left(a + b\right)
```

For any such witness we have

```math
2 \mid \left(a + b\right)
```

```math
\therefore\quad 2 \mid \left(a + b\right)
```

**Referenced results**

**[L1]**

```math
n,m,k\in \mathbb N
```

```math
n \, \left(m + k\right) = n \, m + n \, k
```

Lean source · `Init.Data.Nat.Basic`, line 233.

**[L2]**

```math
\text{set }α,\quad a,b\in α
```

```math
a = b\quad\Longrightarrow\quad b = a
```

Lean source · `Init.Prelude`, line 372.

**Theorem 2**

```math
R\text{ is a commutative ring},\quad a,b\in R
```

```math
\left(a + b\right) \, \left(a - b\right) = a^{2} - b^{2}
```

**Notation**

[Lean declaration for typeclass stating that multiplication](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Ring/Defs.html#RightDistribClass)

[Lean declaration for not-necessarily-unital, not-necessarily-associative ring](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Ring/Defs.html#NonUnitalNonAssocRing)

**Proof**

By simplification using [L3], we obtain:

```math
\left(a + b\right) \, \left(a - b\right) = a \, \left(a - b\right) + b \, \left(a - b\right)
```

By simplification using [L4], we obtain:

```math
a \, \left(a - b\right) + b \, \left(a - b\right) = a \, a - a \, b + \left(b \, a - b \, b\right)
```

```math
\left(a + b\right) \, \left(a - b\right) = a \, \left(a - b\right) + b \, \left(a - b\right),\quad a \, \left(a - b\right) + b \, \left(a - b\right) = a \, a - a \, b + \left(b \, a - b \, b\right)\quad\Longrightarrow\quad \left(a + b\right) \, \left(a - b\right) = a \, a - a \, b + \left(b \, a - b \, b\right)\quad\text{(By transitivity)}
```

```math
a \, a - a \, b + \left(b \, a - b \, b\right) = a^{2} - b^{2}\quad\text{(By algebraic simplification)}
```

```math
\left(a + b\right) \, \left(a - b\right) = a \, a - a \, b + \left(b \, a - b \, b\right),\quad a \, a - a \, b + \left(b \, a - b \, b\right) = a^{2} - b^{2}\quad\Longrightarrow\quad \left(a + b\right) \, \left(a - b\right) = a^{2} - b^{2}\quad\text{(By transitivity)}
```

**Referenced results**

**[L3]**

```math
\begin{gathered}
R\text{ has a multiplication operation},\quad R\text{ has an addition operation},
\\ R\text{ is a typeclass stating that multiplication},\quad a,b,c\in R
\end{gathered}
```

```math
\left(a + b\right) \, c = a \, c + b \, c
```

Lean source · `Mathlib.Algebra.Ring.Defs`, line 84.

**[L4]**

```math
\text{set }α,\quad α\text{ is a not-necessarily-unital, not-necessarily-associative ring},\quad a,b,c\in α
```

```math
a \, \left(b - c\right) = a \, b - a \, c
```

Lean source · `Mathlib.Algebra.Ring.Defs`, line 335.

**Theorem 3**

```math
\begin{gathered}
R\text{ is a commutative ring},\quad R\text{ is a linearly ordered set},
\\ R\text{ has order-preserving and order-reflecting addition, strictly increasing multiplication by positives, and zero below one},
\\ a,t\in R
\end{gathered}
```

```math
\left(a + t\right) \, \left(a - t\right) \le a^{2} \land \left(a + 0\right) \, \left(a - 0\right) = a^{2}
```

**Proof**

By [L5], we obtain:

```math
0 \le t^{2}
```

By [L6], we obtain:

```math
0 \le t^{2}\quad\Longrightarrow\quad a^{2} - t^{2} \le a^{2}
```

By substitution using [2], we obtain:

```math
a^{2} - t^{2} \le a^{2}\quad\Longrightarrow\quad \left(a + t\right) \, \left(a - t\right) \le a^{2}
```

```math
\left(a + 0\right) \, \left(a - 0\right) = a^{2}\quad\text{(By algebraic simplification)}
```

By [L7], we obtain:

```math
\left(a + t\right) \, \left(a - t\right) \le a^{2},\quad \left(a + 0\right) \, \left(a - 0\right) = a^{2}\quad\Longrightarrow\quad \left(a + t\right) \, \left(a - t\right) \le a^{2} \land \left(a + 0\right) \, \left(a - 0\right) = a^{2}
```

**Referenced results**

**[L5]**

```math
\begin{gathered}
R\text{ is a semiring},\quad R\text{ is a linearly ordered set},
\\ R\text{ has the property that a larger element can be written as the smaller plus a summand},
\\ R\text{ has order-preserving multiplication on the left by nonnegative elements},
\\ R\text{ has order-preserving left translations},\quad a\in R
\end{gathered}
```

```math
0 \le a^{2}
```

Lean source · `Mathlib.Algebra.Order.Ring.Unbundled.Basic`, line 607.

**[L6]**

```math
\begin{gathered}
α\text{ is an additive group},\quad α\text{ has a relation written as less than or equal to},
\\ α\text{ has order-preserving left translations},\quad a,b\in α
\end{gathered}
```

```math
0 \le b\quad\Longrightarrow\quad a - b \le a
```

Lean source · `Mathlib.Algebra.Order.Group.Unbundled.Basic`, line 223.

**[L7]**

```math
a,b\colon \text{proposition}
```

```math
a,\quad b\quad\Longrightarrow\quad a \land b
```

Lean source · `Init.Prelude`, line 653.
