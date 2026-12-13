**Theorem 1**

```math
m,n\in \mathbb N
```

```math
\gcd\left(m,n + m\right) = \gcd\left(m,n\right)
```

**Proof**

Apply [L1] with the following substitutions.

Take

```math
n\mapsto n + m
```

```math
\gcd\left(m,n + m\right) \mid m\qquad\text{[F1.1]}
```

Apply [L2] with the following substitutions.

Take

```math
n\mapsto n + m
```

```math
\gcd\left(m,n + m\right) \mid \left(n + m\right)\qquad\text{[F1.2]}
```

By [L3], we obtain:

```math
\text{[F1.2]},\quad \text{[F1.1]}\quad\Longrightarrow\quad \gcd\left(m,n + m\right) \mid \left(n + m - m\right)\qquad\text{[F1.3]}
```

By substitution using [L4], we obtain:

```math
\text{[F1.3]}\quad\Longrightarrow\quad \gcd\left(m,n + m\right) \mid n\qquad\text{[F1.4]}
```

By [L5], we obtain:

```math
\text{[F1.1]}\; \gcd\left(m,n + m\right) \mid m,\quad \text{[F1.4]}\; \gcd\left(m,n + m\right) \mid n\quad\Longrightarrow\quad \gcd\left(m,n + m\right) \mid \gcd\left(m,n\right)\qquad\text{[F1.5]}
```

By [L1], we obtain:

```math
\gcd\left(m,n\right) \mid m\qquad\text{[F1.6]}
```

By [L2], we obtain:

```math
\gcd\left(m,n\right) \mid n\qquad\text{[F1.7]}
```

By [L6], we obtain:

```math
\text{[F1.7]},\quad \text{[F1.6]}\quad\Longrightarrow\quad \gcd\left(m,n\right) \mid \left(n + m\right)\qquad\text{[F1.8]}
```

By [L5], we obtain:

```math
\text{[F1.6]}\; \gcd\left(m,n\right) \mid m,\quad \text{[F1.8]}\; \gcd\left(m,n\right) \mid \left(n + m\right)\quad\Longrightarrow\quad \gcd\left(m,n\right) \mid \gcd\left(m,n + m\right)\qquad\text{[F1.9]}
```

By [L7], we obtain:

```math
\text{[F1.5]}\; \gcd\left(m,n + m\right) \mid \gcd\left(m,n\right),\quad \text{[F1.9]}\; \gcd\left(m,n\right) \mid \gcd\left(m,n + m\right)\quad\Longrightarrow\quad \gcd\left(m,n + m\right) = \gcd\left(m,n\right)
```

**Referenced results**

Common assumptions for [L1], [L2], [L7]

```math
m,n\in \mathbb N
```

**[L1]** · `Init.Data.Nat.Gcd`, line 92

```math
\gcd\left(m,n\right) \mid m
```

**[L2]** · `Init.Data.Nat.Gcd`, line 94

```math
\gcd\left(m,n\right) \mid n
```

**[L7]** · `Init.Data.Nat.Dvd`, line 76

```math
m \mid n,\quad n \mid m\quad\Longrightarrow\quad m = n
```

Common assumptions for [L3], [L5]

```math
k,m,n\in \mathbb N
```

**[L3]** · `Init.Data.Nat.Dvd`, line 128

```math
k \mid m,\quad k \mid n\quad\Longrightarrow\quad k \mid \left(m - n\right)
```

**[L5]** · `Init.Data.Nat.Gcd`, line 100

```math
k \mid m,\quad k \mid n\quad\Longrightarrow\quad k \mid \gcd\left(m,n\right)
```

```math
n,m\in \mathbb N
```

**[L4]** · `Init.Data.Nat.Basic`, line 998

```math
n + m - m = n
```

```math
a,b,c\in \mathbb N
```

**[L6]** · `Init.Data.Nat.Dvd`, line 49

```math
a \mid b,\quad a \mid c\quad\Longrightarrow\quad a \mid \left(b + c\right)
```

**Theorem 2**

```math
m,n\in \mathbb N
```

```math
\gcd\left(m,n + m\right) = \gcd\left(m,n\right)
```

**Proof**

Apply [L8] with the following substitutions.

Take

```math
k\mapsto 1
```

```math
\gcd\left(m,n + 1 \, m\right) = \gcd\left(m,n\right)\qquad\text{[F2.1]}
```

By substitution using [L9], we obtain:

```math
\text{[F2.1]}\quad\Longrightarrow\quad \gcd\left(m,n + m\right) = \gcd\left(m,n\right)
```

**Referenced results**

```math
m,n,k\in \mathbb N
```

**[L8]** · `Init.Data.Nat.Gcd`, line 239

```math
\gcd\left(m,n + k \, m\right) = \gcd\left(m,n\right)
```

```math
M\text{ is a set with multiplication and a multiplicative identity},\quad a\in M
```

**[L9]** · `Mathlib.Algebra.Group.Monoid`, line 91

```math
1 \, a = a
```
