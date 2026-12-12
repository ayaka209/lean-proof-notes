**Theorem 1** A strict bound survives a weak upper bound

```math
a,b,c\in \mathbb N
```

```math
a < b,\quad b \le c\quad\Longrightarrow\quad a < c
```

**Proof**

By [L1], we obtain:

```math
a < b,\quad b \le c\quad\Longrightarrow\quad a < c
```

**Referenced results**

**[L1]**

```math
n,m,k\in \mathbb N
```

```math
n < m,\quad m \le k\quad\Longrightarrow\quad n < k
```

Lean source · `Init.Prelude`, line 2086.

**Theorem 2**

```math
a,b,c,d\in \mathbb N
```

```math
a < b,\quad b \le c,\quad c \le d\quad\Longrightarrow\quad a < d
```

**Proof**

By [1], we obtain:

```math
a < b,\quad b \le c\quad\Longrightarrow\quad a < c\qquad\text{[F2.1]}
```

By [1], we obtain:

```math
\text{[F2.1]}\; a < c,\quad c \le d\quad\Longrightarrow\quad a < d
```

**Theorem 3**

```math
a,b,c,d\in \mathbb N
```

```math
a < b,\quad b \le c,\quad c \le d\quad\Longrightarrow\quad a \ne d
```

**Proof**

By [2], we obtain:

```math
a < b,\quad b \le c,\quad c \le d\quad\Longrightarrow\quad a < d\qquad\text{[F3.1]}
```

By [L2], we obtain:

```math
\text{[F3.1]}\; a < d\quad\Longrightarrow\quad a \ne d
```

**Referenced results**

**[L2]**

```math
a,b\in \mathbb N
```

```math
a < b\quad\Longrightarrow\quad a \ne b
```

Lean source · `Init.Data.Nat.Basic`, line 357.
