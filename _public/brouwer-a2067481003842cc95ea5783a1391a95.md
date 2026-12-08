---
title: Brouwer's theorem
description: From colorful rooms on grids to a fixed point of a continuous self-map of the simplex.
numbering:
  enumerator: "3.%s"
---

:::{div}
:class: bw-classic-intro

Scarf's theorem is finite. Brouwer's theorem is about a continuous map. The bridge is a grid on the simplex, a coloring that compares a point with its image, and two estimates showing that dominant sets on a fine grid are small. A limit of colorful rooms is then a fixed point.
:::

## The statement

Let $n\ge1$. The standard simplex with $n$ coordinates is
$$
\Delta=\Bigl\{x\in\mathbb R^n : x_k\ge0 \text{ for all } k,\ \sum_k x_k=1\Bigr\}.
$$

`````{tab-set}
````{tab-item} Mathematics
:sync: math

:::{prf:theorem} Brouwer
:label: thm-brouwer

Every continuous map $f:\Delta\to\Delta$ has a fixed point.
:::
````

````{tab-item} Lean
:sync: lean

- [`Gametheory.finiteSimplex`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Simplex.lean#L6) {span .bw-lean-file}`Simplex.lean`
- [`Brouwer`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Brouwer.lean#L737) {span .bw-lean-file}`Brouwer.lean`

```lean
def finiteSimplex (R X : Type*) [Semiring R] [PartialOrder R]
    [Fintype X] : Set (X → R) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

variable (f : finiteSimplex ℝ (Fin n) → finiteSimplex ℝ (Fin n))

theorem Brouwer (hf : Continuous f) : ∃ x, f x = x
```

Here `n : ℕ+` is a positive natural number, so the simplex is nonempty. Lean numbers the coordinates $0,\dots,n-1$. This site numbers them $1,\dots,n$. Ivanov's notes use $n+1$ coordinates where Lean uses $n$.
````
`````

The proof has three steps.

1. For each $l$, a grid of spacing $1/l$ with suitable orders and a coloring has a colorful room, by Scarf's theorem.
2. Dominant sets on this grid have diameter $O(n/l)$.
3. A limit of colorful rooms along a subsequence is a fixed point.

(the-grid)=
## The grid and its orders

For a positive integer $l$ let
$$
T_l=\Bigl\{x\in\{0,1,\dots,l\}^n : \sum_k x_k=l\Bigr\}.
$$
The point $x\in T_l$ stands for $x/l\in\Delta$. For each index $i$ order $T_l$ by the $i$-th coordinate and break ties lexicographically:
$$
\begin{gathered}
x<_i y \iff x_i<y_i, \text{ or}\\
x_i=y_i \text{ and } x \text{ precedes } y \text{ lexicographically}.
\end{gathered}
$$
These are linear orders, so Scarf's theorem applies with goods $T_l$ and indices $\{1,\dots,n\}$. The proof uses only one property of the orders.

`````{tab-set}
````{tab-item} Mathematics
:sync: math

:::{prf:lemma} Key property of the orders
:label: lem-keyprop

If $x_i<y_i$ then $x<_i y$.
:::
````

````{tab-item} Lean
:sync: lean

- [`TT`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Brouwer.lean#L21) {span .bw-lean-file}`Brouwer.lean`
- [`TT.Ilt`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Brouwer.lean#L57) {span .bw-lean-file}`Brouwer.lean`
- [`TT.Ilt_keyprop`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Brouwer.lean#L93) {span .bw-lean-file}`Brouwer.lean`
- [`TTtostdSimplex`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Brouwer.lean#L41) {span .bw-lean-file}`Brouwer.lean`

```lean
abbrev TT := {x : Πₗ (_ : Fin n), Fin (l+1) | ∑ i, (x i : ℕ) = l}

abbrev TT.Ilt (x y : TT n l) := toLex (x i, x) < toLex (y i, y)
```

The type `Πₗ` is the function type with its lexicographic order, so `toLex (x i, x)` compares first the $i$-th coordinate and then the whole vector.
````
`````

(the-coloring)=
## The coloring

`````{tab-set}
````{tab-item} Mathematics
:sync: math

Color $x\in T_l$ by an index $i$ with
$$
\frac{x_i}{l}\le f\Bigl(\frac xl\Bigr)_i.
$$
Such an index exists. Both $x/l$ and $f(x/l)$ have coordinates summing to $1$, so they cannot satisfy $x_k/l>f(x/l)_k$ for every $k$. Any choice of index works. Lean picks one with `Classical.choice`. The figures on this site take the least one.
````

````{tab-item} Lean
:sync: lean

- [`stdSimplex.upidx`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Brouwer.lean#L378) {span .bw-lean-file}`Brouwer.lean`
- [`Fcolor`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Brouwer.lean#L399) {span .bw-lean-file}`Brouwer.lean`
````
`````

{span .classic-runin}`The running example.` The figures use $n=3$ and the linear map $f(x)=Ax$ with
$$
A=\begin{pmatrix}0.1&0.6&0.5\\0.6&0.1&0.2\\0.3&0.3&0.3\end{pmatrix}.
$$
Each column of $A$ sums to $1$, so $f$ maps $\Delta$ to itself. Its fixed point is $z=(0.38,\,0.32,\,0.30)$. For example, $x=(1,1,0)$ on the grid with $l=2$ is the point $(0.5,0.5,0)$ with image $(0.35,0.35,0.30)$. The first two coordinates go down and the third does not, so $c(x)=3$.

## Dominant sets are small

This is the only place where the geometry of the simplex enters. Measure in grid units, so that coordinates of points of $T_l$ are integers.

`````{tab-set}
````{tab-item} Mathematics
:sync: math

:::{prf:theorem} Size bounds
:label: thm-size

Let $\sigma\subseteq T_l$ be nonempty and dominant for $C$. Then for all $x,y\in\sigma$ and every $i$,
$$
|x_i-y_i|<2(n+1),
$$
and $x_i<n+1$ for every $x\in\sigma$ and $i\notin C$.
:::
````

````{tab-item} Lean
:sync: lean

- [`size_bound_key`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Brouwer.lean#L100) {span .bw-lean-file}`Brouwer.lean`
- [`size_bound_in`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Brouwer.lean#L210) {span .bw-lean-file}`Brouwer.lean`
- [`size_bound_out`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Brouwer.lean#L323) {span .bw-lean-file}`Brouwer.lean`

```lean
theorem size_bound_in (σ : Finset (TT n l)) (C : Finset (Fin n))
    (h : TT.ILO.isDominant σ C) :
    ∀ x ∈ σ, ∀ y ∈ σ, ∀ i : Fin n,
      abs ((x i : ℤ) - (y i : ℤ)) < 2 * (n + 1)

theorem size_bound_out (σ : Finset (TT n l)) (C : Finset (Fin n))
    (h : TT.ILO.isDominant σ C) :
    ∀ x ∈ σ, ∀ i ∉ C, (x i : ℤ) < n + 1
```
````
`````

:::{div}
:class: bw-proof

{span .classic-runin}`Proof.` For $k\in C$ let $m_k=\min_{x\in\sigma}x_k$. First,
$$
l<\sum_{k\in C}m_k+|C|.
$$
Otherwise $\sum_{k\in C}(m_k+1)\le l$, and there is a point $M\in T_l$ with $M_k\ge m_k+1$ for every $k\in C$: put the remaining mass on any coordinate. By {prf:ref}`lem-keyprop`, $M$ lies above $\min_k\sigma$ in every order $<_k$ with $k\in C$, because $\min_k\sigma$ has $k$-th coordinate $m_k$. This contradicts dominance.

Now let $x\in\sigma$. For $i\in C$,
$$
\begin{aligned}
x_i-m_i&\le\sum_{k\in C}(x_k-m_k)\\
&\le l-\sum_{k\in C}m_k<|C|\le n.
\end{aligned}
$$
For $i\notin C$,
$$
\begin{aligned}
x_i&\le l-\sum_{k\in C}x_k\\
&\le l-\sum_{k\in C}m_k<|C|\le n.
\end{aligned}
$$
So every coordinate of a point of $\sigma$ lies in a window of width less than $n$, which gives both bounds.
:::

The proof gives the constant $n$ in place of $2(n+1)$ and $n+1$. The Lean statements use the weaker constants, which are all the limit needs: after dividing by $l$, the diameter of $\sigma$ is $O(n/l)$.

## Passing to the limit

:::{figure} assets/shrinking-rooms.svg
:alt: Three triangles for grids of spacing 1/4, 1/16 and 1/64. In each, a small outlined triangle marks a colorful room, and a cross marks the fixed point. The room shrinks and approaches the cross as the grid gets finer.
:class: bw-wide

{span .classic-runin}`Figure 9.` The colorful room reached by the walk of type 1, on grids of spacing $1/4$, $1/16$ and $1/64$. The cross is the fixed point $z$. The color regions are visible on the finest grid: each meets the others near $z$.
:::

`````{tab-set}
````{tab-item} Mathematics
:sync: math

For every $l$ choose a colorful room $(\sigma_l,C_l)$ on $T_l$ and a point $x^{(l)}\in\sigma_l$. Then refine twice.

1. There are finitely many subsets of the index set, so along a subsequence $C_l=C$ is constant.
2. The simplex is compact, so along a further subsequence $x^{(l)}/l\to z\in\Delta$.

By {prf:ref}`thm-size`, every point of $\sigma_l$, divided by $l$, then also converges to $z$.

{span .classic-runin}`Outside C.` For $i\notin C$, the bound $x_i<n+1$ gives $z_i=0$.

{span .classic-runin}`Inside C.` For $i\in C$ the room is colorful, so $\sigma_l$ contains a point $y$ of color $i$, with $y_i/l\le f(y/l)_i$. Both sides converge, the right side because $f$ is continuous. So $z_i\le f(z)_i$.

{span .classic-runin}`Summing.` Since $z_i=0$ outside $C$,
$$
1=\sum_{i\in C}z_i\le\sum_{i\in C}f(z)_i\le\sum_{i}f(z)_i=1.
$$
Equality holds throughout. So $f(z)_i=0=z_i$ for $i\notin C$, and $f(z)_i=z_i$ for $i\in C$ because each term of the first sum is at most the corresponding term of the second. Hence $f(z)=z$.
````

````{tab-item} Lean
:sync: lean

- [`room_seq`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Brouwer.lean#L401) {span .bw-lean-file}`Brouwer.lean`
- [`gpkg`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Brouwer.lean#L506) {span .bw-lean-file}`Brouwer.lean`
- [`hpkg`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Brouwer.lean#L567) {span .bw-lean-file}`Brouwer.lean`
- [`tendsto_diam_to_zero`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Brouwer.lean#L575) {span .bw-lean-file}`Brouwer.lean`
- [`dominant_coords_tend_to_zero`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Brouwer.lean#L516) {span .bw-lean-file}`Brouwer.lean`
- [`f_coords_ge_z_coords`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Brouwer.lean#L642) {span .bw-lean-file}`Brouwer.lean`

The Lean names match the steps. `room_seq f l'` is the colorful room on the grid with $l=l'+1$. `gpkg` packages the first subsequence together with the constant set $C$, and `hpkg` packages the second subsequence with its limit $z$. The final proof of `Brouwer` is the summing argument above, written as a chain of `Finset.sum` inequalities.
````
`````

## Exercises

1. Where is the continuity of $f$ used?

   :::{dropdown} Answer
   Only in the step "inside $C$", to pass from $y_i/l\le f(y/l)_i$ to $z_i\le f(z)_i$. In Lean it enters through `f_coords_ge_z_coords`, the only lemma of the limit that takes the hypothesis `hf : Continuous f`.
   :::

2. Why is the constant set $C$ needed? Could one take a subsequence along which only the points converge?

   :::{dropdown} Answer
   The summing step uses one set $C$ for all terms: coordinates outside $C$ vanish in the limit, and colors inside $C$ appear in every room. If $C_l$ changed along the sequence, neither statement would pass to the limit for a fixed index.
   :::

3. Run the coloring rule by hand for the point $x=(2,0,0)$ with $l=2$ and the running example.

   :::{dropdown} Answer
   The point is $e_1=(1,0,0)$ and its image is the first column of $A$, $(0.1,0.6,0.3)$. The first coordinate drops from $1$ to $0.1$, and the second rises from $0$ to $0.6$, so the least admissible index is $2$, and $c(200)=2$.
   :::

4. Suppose the fixed point $z$ found by the limit is not a vertex of $\Delta$. Show that the colorful rooms along the subsequence have at least two points each.

   :::{dropdown} Answer
   A colorful room satisfies $|\sigma|=|C|$ and $c$ is a bijection from $\sigma$ to $C$. In the limit argument, $z_i=0$ for every $i\notin C$, so $C$ contains every index with $z_i>0$. A point that is not a vertex has at least two positive coordinates, so $|C|\ge2$ and $|\sigma_l|=|C|\ge2$. The points are close together but distinct.
   :::
