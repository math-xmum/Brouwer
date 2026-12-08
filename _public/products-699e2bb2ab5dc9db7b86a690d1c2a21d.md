---
title: Products of simplices
description: A continuous retraction from one large simplex onto a product of simplices, and the fixed-point theorem it carries.
numbering:
  enumerator: "4.%s"
---

:::{div}
:class: bw-classic-intro

A profile of mixed strategies is a point of a product of simplices, one for each player. Brouwer's theorem has to be moved from one simplex to such a product. The formalization does it with a retraction: a continuous map from one large simplex onto the product that is the identity on an embedded copy. Most of the work is to make the map well defined everywhere.
:::

## From a retraction to a fixed point

Let $X$ be a space in which every continuous self-map has a fixed point. Let $e:Y\to X$ and $p:X\to Y$ be continuous with $p\circ e=\mathrm{id}_Y$. Then every continuous $f:Y\to Y$ has a fixed point.

Indeed, $g=e\circ f\circ p$ is a continuous self-map of $X$. If $g(x)=x$, put $y=p(x)$. Then
$$
f(y)=p\bigl(e(f(p(x)))\bigr)=p(g(x))=p(x)=y.
$$

:::{figure} assets/retraction-diagram.svg
:alt: A square of four arrows. Across the top, g, which is e after f after p, goes from X to X. On the left, p goes down from X to Y. Across the bottom, f goes from Y to Y. On the right, e goes up from Y to X. Notes at the left read X equals the simplex Delta N and Y equals P.
:width: 380px

{span .classic-runin}`Figure 10.` The map $g$ goes down by $p$, across by $f$, and back up by $e$. In this chapter $X=\Delta_N$ and $Y=P$.
:::

So it suffices to embed the product in a simplex and retract back.

## Flat coordinates

`````{tab-set}
````{tab-item} Mathematics
:sync: math

Fix finitely many blocks $i\in I$ with sizes $n_i\ge1$, and let $N=\sum_i n_i$. The product is
$$
P=\prod_{i\in I}\Delta_{n_i},
$$
and the large simplex is $\Delta_N$. List the coordinates of $\Delta_N$ block by block. A coordinate is then a pair $(i,j)$ with $1\le j\le n_i$. In Lean, `index_combine` and `index_split` are the two directions of the bijection between $\{0,\dots,N-1\}$ and such pairs, with block $i$ starting at the prefix sum of the earlier sizes. They need a linear order on $I$, which `Fin n` has.
````

````{tab-item} Lean
:sync: lean

- [`index_split`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Brouwer_product.lean#L107) {span .bw-lean-file}`Brouwer_product.lean`
- [`index_combine`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Brouwer_product.lean#L118) {span .bw-lean-file}`Brouwer_product.lean`
- [`index_split_combine_inverse`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Brouwer_product.lean#L141) {span .bw-lean-file}`Brouwer_product.lean`
````
`````

## The embedding

`````{tab-set}
````{tab-item} Mathematics
:sync: math

Give block $i$ the weight $w_i=n_i/N$ and set
$$
e(y)_{(i,j)}=w_i\,y_i(j).
$$
The coordinates are nonnegative and sum to $\sum_i w_i=1$, so $e(y)\in\Delta_N$. The block sums of $e(y)$ are exactly the weights $w_i$.
````

````{tab-item} Lean
:sync: lean

- [`embed_from_product`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Brouwer_product.lean#L382) {span .bw-lean-file}`Brouwer_product.lean`
- [`embed_continuous`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Brouwer_product.lean#L636) {span .bw-lean-file}`Brouwer_product.lean`
````
`````

{span .classic-runin}`Two blocks of size two.` Here $N=4$, the large simplex is a tetrahedron, and each block is one of two opposite edges. The product $P$ is a square. Both weights are $1/2$, so $e(P)$ is the set of points whose two block sums equal $1/2$, the middle section of the tetrahedron.

:::{figure} assets/square-in-tetrahedron.svg
:alt: A tetrahedron with vertices labeled (1,1), (1,2), (2,1) and (2,2). The edge from (1,1) to (1,2) is drawn heavy and labeled block 1, and the opposite edge from (2,1) to (2,2) is heavy and labeled block 2. A shaded square, labeled e(P), has its corners at the midpoints of the four remaining edges. Its sides are labeled y1 and y2, and its center is labeled u.
:width: 480px

{span .classic-runin}`Figure 11.` Blocks of sizes $2$ and $2$. The square $e(P)$ has its corners at the midpoints of the four edges that join the two blocks. Moving along one side changes $y_1$, and along the other $y_2$. The uniform point $u$ is its center.
:::

## The retraction

The obvious way back is to normalize each block: divide the block by its sum $s_i(x)$. This fails when a block of $x$ is entirely zero. The formalization first pushes $x$ toward the uniform point $u=(1/N,\dots,1/N)$, just enough to make every block sum positive, and only as much as needed so that points with the right block sums are not moved.

`````{tab-set}
````{tab-item} Mathematics
:sync: math

:::{prf:definition} Adaptive push
:label: def-push

For $x\in\Delta_N$ let
$$
\begin{aligned}
d(x)&=\sum_i\max\bigl(0,\ w_i-s_i(x)\bigr),\\[4pt]
t(x)&=\frac{d(x)}{1+d(x)},\\[6pt]
x'&=(1-t)\,x+t\,u.
\end{aligned}
$$
The retraction is $p(x)_i(j)=x'_{(i,j)}/s_i(x')$.
:::
````

````{tab-item} Lean
:sync: lean

- [`deficit`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Brouwer_product.lean#L247) {span .bw-lean-file}`Brouwer_product.lean`
- [`tPush`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Brouwer_product.lean#L251) {span .bw-lean-file}`Brouwer_product.lean`
- [`pushTowardsZ`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Brouwer_product.lean#L255) {span .bw-lean-file}`Brouwer_product.lean`

```lean
noncomputable def deficit (x : BigSimplex card) : ℝ :=
  ∑ i, max (0 : ℝ) ((blockWeight card i) - blockSum card i x)

noncomputable def tPush (x : BigSimplex card) : ℝ :=
  (deficit card x) / (1 + deficit card x)
```

In Lean, `card i` is $n_i$, `BigSimplex card` is $\Delta_N$, and `z_uniform` is $u$.
````
`````

The deficit $d$ measures how far the block sums fall short of the weights. The push size $t$ lies in $[0,1)$ and is zero exactly when $d$ is zero. The uniform point has block sums $w_i$, so
$$
s_i(x')=(1-t)\,s_i(x)+t\,w_i.
$$

`````{tab-set}
````{tab-item} Mathematics
:sync: math

:::{prf:lemma} The push makes every block positive
:label: lem-push

For every $x\in\Delta_N$ and every block $i$, $s_i(x')>0$.
:::
````

````{tab-item} Lean
:sync: lean

- [`blockSum_pushTowardsZ_pos`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Brouwer_product.lean#L540) {span .bw-lean-file}`Brouwer_product.lean`
````
`````

:::{div}
:class: bw-proof

{span .classic-runin}`Proof.` If $d(x)=0$ then $t=0$ and $s_i(x')=s_i(x)\ge w_i>0$. If $d(x)>0$ then $t>0$ and $s_i(x')\ge t\,w_i>0$.
:::

`````{tab-set}
````{tab-item} Mathematics
:sync: math

:::{prf:lemma} Retraction
:label: lem-retract

The map $p$ is continuous and $p(e(y))=y$ for every $y\in P$.
:::
````

````{tab-item} Lean
:sync: lean

- [`project_to_product`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Brouwer_product.lean#L302) {span .bw-lean-file}`Brouwer_product.lean`
- [`project_embed_id`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Brouwer_product.lean#L421) {span .bw-lean-file}`Brouwer_product.lean`
- [`project_continuous`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Brouwer_product.lean#L610) {span .bw-lean-file}`Brouwer_product.lean`
````
`````

:::{div}
:class: bw-proof

{span .classic-runin}`Proof.` Block sums, $\max$, sums and quotients by the positive number $1+d$ are continuous, and the final division is by $s_i(x')>0$. For $x=e(y)$ every block sum equals $w_i$, so $d=0$, $t=0$, $x'=x$, and dividing block $i$ by $w_i$ returns $y_i$.
:::

{span .classic-runin}`A worked example.` Two blocks of sizes $2$ and $3$, so $N=5$ and $w=(2/5,3/5)$. Take $x=(0.7,\,0.3\mid0,\,0,\,0)$, whose second block is empty. Then $d=0.6$, $t=0.375$, and
$$
\begin{aligned}
x'&=0.625\,x+0.375\,u\\
&=(0.5125,\ 0.2625\mid0.075,\ 0.075,\ 0.075),
\end{aligned}
$$
with block sums $0.775$ and $0.225$. Normalizing gives
$$
p(x)=\bigl((0.661,\ 0.339),\ (1/3,\ 1/3,\ 1/3)\bigr).
$$
The empty block becomes uniform. The other block moves from $(0.7,0.3)$ to $(0.661,0.339)$: the push pulls it slightly toward uniform. On the embedded copy of $P$ there is no push and nothing moves.

:::{figure} assets/push-bars.svg
:alt: Three bars of equal length, each divided into the five coordinates, with a dashed line at two fifths of the length. The first bar, x, has two cells, 0.7 and 0.3, and nothing in the second block. The second bar, x prime, has cells 0.5125 and 0.2625 followed by three cells of 0.075. In the third bar, p of x, the first block ends at the dashed line with cells 0.661 and 0.339, and the second block has three equal cells of one third.
:class: bw-wide

{span .classic-runin}`Figure 12.` The worked example. Each bar has length $1$ and is cut into the five coordinates. The dashed line marks the weight $w_1=2/5$. In $x$ the second block is empty, and the push gives it the sum $0.225$. The last bar shows $p(x)$ with block $i$ drawn at width $w_i$, which is the point $e(p(x))$.
:::

{span .classic-runin}`A picture.` With blocks of sizes $2$ and $1$ the large simplex is a triangle and $e(P)$ is a segment across it, at one third of the height. The push moves $x$ along the line toward $u$. The second block has a single coordinate, so dividing by the block sums projects $x'$ from the vertex of that block onto the segment.

:::{figure} assets/retraction-triangle.svg
:alt: A triangle with bottom vertices (1,1) and (1,2), labeled block 1, and top vertex (2,1), labeled block 2. A heavy horizontal segment labeled e(P) crosses it at one third of the height, with the point u at its middle. Eleven thin lines run from the bottom edge up through the segment to the two slanted sides, bending where they cross the segment. A point x on the left side near the top is joined by an arrow to a point x prime, a short way toward u, and a second arrow runs from x prime down to the segment.
:width: 480px

{span .classic-runin}`Figure 13.` Blocks of sizes $2$ and $1$. The heavy segment is $e(P)$. Each thin line is the set of points that $e\circ p$ sends to one point of the segment, and it bends where it crosses the segment. The point $x=(0.15,\,0\mid0.85)$ is pushed toward $u$ to $x'$, and $x'$ is then projected from the top vertex.
:::

## The theorem

`````{tab-set}
````{tab-item} Mathematics
:sync: math

:::{prf:theorem} Brouwer for products of simplices
:label: thm-brouwer-product

Every continuous self-map of a finite product of standard simplices has a fixed point.
:::
````

````{tab-item} Lean
:sync: lean

- [`Brouwer_Product`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Brouwer_product.lean#L664) {span .bw-lean-file}`Brouwer_product.lean`
- [`Brouwer.mixedGame`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Nash.lean#L264) {span .bw-lean-file}`Nash.lean`

```lean
theorem Brouwer_Product
    (f : ProductSimplices card → ProductSimplices card)
    (hf : Continuous f) :
    ∃ x : ProductSimplices card, f x = x := by
  let f_lifted : BigSimplex card → BigSimplex card :=
    embed_from_product card ∘ f ∘ project_to_product card
  ...
  obtain ⟨x_big, hx_big⟩ := Brouwer f_lifted hf_lifted
  use project_to_product card x_big
```

`Brouwer_Product` works with blocks indexed by a linearly ordered type and simplices on `Fin (card i)`. Games have arbitrary finite types of players and strategies. `Brouwer.mixedGame` closes the gap: it numbers the players by `Fin n` and the strategies of each player by `Fin`, transports the map along these bijections, and transports the fixed point back.
````
`````

The proof is the first section of this chapter with $X=\Delta_N$, $Y=P$, and {prf:ref}`thm-brouwer` for $\Delta_N$.

## Exercises

1. Why not take $t=\min(d,1)$ instead of $d/(1+d)$?

   :::{dropdown} Answer
   That also works: it is continuous, lies in $[0,1]$, and vanishes exactly when $d=0$. With $t=1$ the pushed point is $u$, whose block sums are positive. The choice $d/(1+d)$ is a single formula with no case split: a quotient by a positive number.
   :::

2. Show that $d(x)=0$ exactly when every block sum of $x$ equals its weight, that is, exactly when $x$ lies in the image of $e$.

   :::{dropdown} Answer
   If $d(x)=0$ then $s_i(x)\ge w_i$ for every $i$. Both families sum to $1$, so $s_i(x)=w_i$. Then $x=e(y)$ with $y_i(j)=x_{(i,j)}/w_i$. The converse was shown in the proof of {prf:ref}`lem-retract`.
   :::

3. Compute $p(x)$ for $x=(0,\,0\mid0.2,\,0.3,\,0.5)$ with the block sizes of the worked example.

   :::{dropdown} Answer
   The block sums are $0$ and $1$, so $d=0.4$ and $t=2/7$. Then $x'=\tfrac57x+\tfrac27u$. The first block is $(2/35,\,2/35)$. The second is $(14/70,\,19/70,\,29/70)$, with sum $31/35$. Normalizing,
   $$
   p(x)=\Bigl(\bigl(\tfrac12,\ \tfrac12\bigr),\ \bigl(\tfrac{14}{62},\ \tfrac{19}{62},\ \tfrac{29}{62}\bigr)\Bigr),
   $$
   which is about $\bigl((0.5,\,0.5),\ (0.226,\,0.306,\,0.468)\bigr)$.
   :::
