**Theorem 1**

$$
m,n\in \mathbb N
$$

$$
\gcd\left(m,n + m\right) = \gcd\left(m,n\right)
$$

**Proof**

Apply [L1] with the following substitutions.

Take

$$
n\mapsto n + m
$$

$$
\gcd\left(m,n + m\right) \mid m\qquad\text{[F1.1]}
$$

Apply [L2] with the following substitutions.

Take

$$
n\mapsto n + m
$$

$$
\gcd\left(m,n + m\right) \mid \left(n + m\right)\qquad\text{[F1.2]}
$$

By [L3], we obtain:

$$
\text{[F1.2]},\quad \text{[F1.1]}\quad\Longrightarrow\quad \gcd\left(m,n + m\right) \mid \left(n + m - m\right)\qquad\text{[F1.3]}
$$

By substitution using [L4], we obtain:

$$
\text{[F1.3]}\quad\Longrightarrow\quad \gcd\left(m,n + m\right) \mid n\qquad\text{[F1.4]}
$$

By [L5], we obtain:

$$
\text{[F1.1]}\; \gcd\left(m,n + m\right) \mid m,\quad \text{[F1.4]}\; \gcd\left(m,n + m\right) \mid n\quad\Longrightarrow\quad \gcd\left(m,n + m\right) \mid \gcd\left(m,n\right)\qquad\text{[F1.5]}
$$

By [L1], we obtain:

$$
\gcd\left(m,n\right) \mid m\qquad\text{[F1.6]}
$$

By [L2], we obtain:

$$
\gcd\left(m,n\right) \mid n\qquad\text{[F1.7]}
$$

By [L6], we obtain:

$$
\text{[F1.7]},\quad \text{[F1.6]}\quad\Longrightarrow\quad \gcd\left(m,n\right) \mid \left(n + m\right)\qquad\text{[F1.8]}
$$

By [L5], we obtain:

$$
\text{[F1.6]}\; \gcd\left(m,n\right) \mid m,\quad \text{[F1.8]}\; \gcd\left(m,n\right) \mid \left(n + m\right)\quad\Longrightarrow\quad \gcd\left(m,n\right) \mid \gcd\left(m,n + m\right)\qquad\text{[F1.9]}
$$

By [L7], we obtain:

$$
\text{[F1.5]}\; \gcd\left(m,n + m\right) \mid \gcd\left(m,n\right),\quad \text{[F1.9]}\; \gcd\left(m,n\right) \mid \gcd\left(m,n + m\right)\quad\Longrightarrow\quad \gcd\left(m,n + m\right) = \gcd\left(m,n\right)
$$

**Referenced results**

**[L1]**

$$
m,n\in \mathbb N
$$

$$
\gcd\left(m,n\right) \mid m
$$

Lean source · `Init.Data.Nat.Gcd`, line 92.

**[L2]**

$$
m,n\in \mathbb N
$$

$$
\gcd\left(m,n\right) \mid n
$$

Lean source · `Init.Data.Nat.Gcd`, line 94.

**[L3]**

$$
k,m,n\in \mathbb N
$$

$$
k \mid m,\quad k \mid n\quad\Longrightarrow\quad k \mid \left(m - n\right)
$$

Lean source · `Init.Data.Nat.Dvd`, line 128.

**[L4]**

$$
n,m\in \mathbb N
$$

$$
n + m - m = n
$$

Lean source · `Init.Data.Nat.Basic`, line 998.

**[L5]**

$$
k,m,n\in \mathbb N
$$

$$
k \mid m,\quad k \mid n\quad\Longrightarrow\quad k \mid \gcd\left(m,n\right)
$$

Lean source · `Init.Data.Nat.Gcd`, line 100.

**[L6]**

$$
a,b,c\in \mathbb N
$$

$$
a \mid b,\quad a \mid c\quad\Longrightarrow\quad a \mid \left(b + c\right)
$$

Lean source · `Init.Data.Nat.Dvd`, line 49.

**[L7]**

$$
m,n\in \mathbb N
$$

$$
m \mid n,\quad n \mid m\quad\Longrightarrow\quad m = n
$$

Lean source · `Init.Data.Nat.Dvd`, line 76.

**Theorem 2**

$$
m,n\in \mathbb N
$$

$$
\gcd\left(m,n + m\right) = \gcd\left(m,n\right)
$$

**Proof**

Apply [L8] with the following substitutions.

Take

$$
k\mapsto 1
$$

$$
\gcd\left(m,n + 1 \, m\right) = \gcd\left(m,n\right)\qquad\text{[F2.1]}
$$

By substitution using [L9], we obtain:

$$
\text{[F2.1]}\quad\Longrightarrow\quad \gcd\left(m,n + m\right) = \gcd\left(m,n\right)
$$

**Referenced results**

**[L8]**

$$
m,n,k\in \mathbb N
$$

$$
\gcd\left(m,n + k \, m\right) = \gcd\left(m,n\right)
$$

Lean source · `Init.Data.Nat.Gcd`, line 239.

**[L9]**

$$
M\text{ is a set with multiplication and a multiplicative identity},\quad a\in M
$$

$$
1 \, a = a
$$

Lean source · `Mathlib.Algebra.Group.Monoid`, line 91.
