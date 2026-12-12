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

**[L1]**

```math
m,n\in \mathbb N
```

```math
\gcd\left(m,n\right) \mid m
```

Lean source · `Init.Data.Nat.Gcd`, line 92.

**[L2]**

```math
m,n\in \mathbb N
```

```math
\gcd\left(m,n\right) \mid n
```

Lean source · `Init.Data.Nat.Gcd`, line 94.

**[L3]**

```math
k,m,n\in \mathbb N
```

```math
k \mid m,\quad k \mid n\quad\Longrightarrow\quad k \mid \left(m - n\right)
```

Lean source · `Init.Data.Nat.Dvd`, line 128.

**[L4]**

```math
n,m\in \mathbb N
```

```math
n + m - m = n
```

Lean source · `Init.Data.Nat.Basic`, line 998.

**[L5]**

```math
k,m,n\in \mathbb N
```

```math
k \mid m,\quad k \mid n\quad\Longrightarrow\quad k \mid \gcd\left(m,n\right)
```

Lean source · `Init.Data.Nat.Gcd`, line 100.

**[L6]**

```math
a,b,c\in \mathbb N
```

```math
a \mid b,\quad a \mid c\quad\Longrightarrow\quad a \mid \left(b + c\right)
```

Lean source · `Init.Data.Nat.Dvd`, line 49.

**[L7]**

```math
m,n\in \mathbb N
```

```math
m \mid n,\quad n \mid m\quad\Longrightarrow\quad m = n
```

Lean source · `Init.Data.Nat.Dvd`, line 76.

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

**[L8]**

```math
m,n,k\in \mathbb N
```

```math
\gcd\left(m,n + k \, m\right) = \gcd\left(m,n\right)
```

Lean source · `Init.Data.Nat.Gcd`, line 239.

**[L9]**

```math
M\text{ is a set with multiplication and a multiplicative identity},\quad a\in M
```

```math
1 \, a = a
```

Lean source · `Mathlib.Algebra.Group.Monoid`, line 91.
