---
title: Rooms and doors
description: Linear orders on a finite set, dominant sets, and the building of rooms and doors behind Scarf's theorem.
numbering:
  enumerator: "1.%s"
---

:::{div}
:class: bw-classic-intro

Scarf's theorem is about a finite set with several linear orders on it. This chapter sets up the vocabulary of dominant sets, rooms and doors, works through a six-point example, and proves the two facts that make rooms and doors behave like a building. An outside door opens into exactly one room, and an internal door into exactly two.
:::

## The setting

Fix a finite nonempty set $T$ and a finite set $I$. For every $i\in I$ fix a linear order $<_i$ on $T$. In economic language the elements of $T$ are goods and each $i$ is a trader who ranks them. Later, $i$ will also be a color.

For a nonempty $\sigma\subseteq T$ write $\min_i\sigma$ for the least element of $\sigma$ in the order $<_i$.

`````{tab-set}
````{tab-item} Mathematics
:sync: math

:::{prf:definition} Dominant set
:label: def-dominant

Let $\sigma\subseteq T$ and $C\subseteq I$. The set $\sigma$ is **dominant** for $C$ if for every $y\in T$ there is $i\in C$ with $y\le_i x$ for all $x\in\sigma$.
:::
````

````{tab-item} Lean
:sync: lean

- [`IndexedLOrder`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Scarf.lean#L89) {span .bw-lean-file}`Scarf.lean`
- [`IndexedLOrder.isDominant`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Scarf.lean#L108) {span .bw-lean-file}`Scarf.lean`

```lean
class IndexedLOrder (I T : Type*) where
  IST : I → LinearOrder T

def isDominant := ∀ y, ∃ i ∈ C, ∀ x ∈ σ, y ≤[i] x
```

The notation `y ≤[i] x` is $y\le_i x$. The Lean definition is the first form of the definition above, with the quantifiers in the same order.
````
`````

Equivalently, no $y\in T$ lies strictly above $\min_i\sigma$ in every order $<_i$ with $i\in C$. No good beats the worst element of $\sigma$ for all the traders in $C$ at once. The empty set is dominant for $C$ exactly when $C$ is nonempty.

`````{tab-set}
````{tab-item} Mathematics
:sync: math

:::{prf:lemma} Shape of a dominant set
:label: lem-dominant

Let $\sigma$ be nonempty and dominant for $C$. Then
$$
\sigma=\{\min_i\sigma : i\in C\},
$$
so $|\sigma|\le|C|$. Every subset of $\sigma$ is dominant for $C$, and $\sigma$ is dominant for every $D\supseteq C$.
:::
````

````{tab-item} Lean
:sync: lean

- [`keylemma_of_dominant`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Scarf.lean#L138) {span .bw-lean-file}`Scarf.lean`
- [`card_le_of_isDominant`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Scarf.lean#L159) {span .bw-lean-file}`Scarf.lean`
- [`Dominant_of_subset`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Scarf.lean#L118) {span .bw-lean-file}`Scarf.lean`
````
`````

:::{div}
:class: bw-proof

{span .classic-runin}`Proof.` Let $x\in\sigma$. Dominance applied to $y=x$ gives $i\in C$ with $x\le_i x'$ for every $x'\in\sigma$, so $x=\min_i\sigma$. Hence every element of $\sigma$ is one of the minima. For a subset $\tau\subseteq\sigma$, the index $i$ that works for $y$ and $\sigma$ also works for $y$ and $\tau$. Enlarging $C$ only offers more choices of $i$.
:::

## Cells, rooms and doors

`````{tab-set}
````{tab-item} Mathematics
:sync: math

A **cell** is a pair $(\sigma,C)$ with $\sigma$ dominant for $C$. By the lemma, $|\sigma|\le|C|$. The two extreme cases get names.

- A **room** is a cell with $|C|=|\sigma|$.
- A **door** is a cell with $|C|=|\sigma|+1$.

A pair $(\tau,D)$ is a **door of** the cell $(\sigma,C)$ if it is obtained in one of two ways.

1. Remove a good: $(\tau,D)=(\sigma-x,\,C)$ for some $x\in\sigma$.
2. Add an index: $(\tau,D)=(\sigma,\,C+j)$ for some $j\notin C$.

Both moves keep dominance, by the lemma. Both raise $|C|-|\sigma|$ by one, so a door of a cell is a door, and the cell is then a room. A room $(\sigma,C)$ has $|\sigma|$ doors of the first kind and $|I|-|C|$ of the second, so it has exactly $|I|$ doors. A door $(\tau,D)$ is an **outside door** if $\tau=\varnothing$, and an **internal door** otherwise.
````

````{tab-item} Lean
:sync: lean

- [`isRoom`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Scarf.lean#L178) {span .bw-lean-file}`Scarf.lean`
- [`isDoor`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Scarf.lean#L187) {span .bw-lean-file}`Scarf.lean`
- [`isDoorof`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Scarf.lean#L192) {span .bw-lean-file}`Scarf.lean`

```lean
inductive isDoorof (τ : Finset T) (D : Finset I)
    (σ : Finset T) (C : Finset I) : Prop
  | idoor (h0 : isCell σ C) (h1 : isDoor τ D) (x : T)
      (h1 : x ∉ τ) (h2 : insert x τ = σ) (h3 : D = C)
  | odoor (h0 : isCell σ C) (h1 : isDoor τ D) (j : I)
      (h1 : j ∉ C) (h2 : τ = σ) (h3 : D = insert j C)
```

The two constructors are the two moves, read from the door's side: the room is the door plus one good, or the door minus one index.
````
`````

(six-points)=
## A six-point example

Take $n=3$ indices and the six points of the plane $x_1+x_2+x_3=2$ with nonnegative integer coordinates. Order them by one coordinate at a time. Two points with the same $i$-th coordinate are compared lexicographically, as in the Lean code of [Chapter 3](./brouwer.md#the-grid). We write $200$ for $(2,0,0)$ and so on.

:::{figure} assets/six-points.svg
:alt: Six points in a triangle, labeled (2,0,0), (0,2,0), (0,0,2) at the corners and (1,1,0), (1,0,1), (0,1,1) at the midpoints of the sides.
:width: 340px

{span .classic-runin}`Figure 2.` The six points with $x_1+x_2+x_3=2$.
:::

| Order | From least to greatest |
| --- | --- |
| $<_1$ | $002 < 011 < 020 < 101 < 110 < 200$ |
| $<_2$ | $002 < 101 < 200 < 011 < 110 < 020$ |
| $<_3$ | $020 < 110 < 200 < 011 < 101 < 002$ |

:::{figure} assets/orders.svg
:alt: Three copies of the triangle of six points, one for each order. In each, the points are numbered 1 to 6 from least to greatest, and shaded bands join the points that share the coordinate the order compares. For the first order the numbers run 1, 2, 3 down the right side, then 4 and 5, and 6 at the bottom-left corner. For the second they run 1, 2, 3 down the left side, then 4 and 5, and 6 at the bottom-right corner. For the third they run 1, 2, 3 along the bottom from right to left, then 4 and 5, and 6 at the top.
:class: bw-wide

{span .classic-runin}`Figure 3.` The three orders. The number at a point is its rank, from $1$ for the least to $6$ for the greatest. A band joins the points with the same $i$-th coordinate. The order $<_i$ runs through the bands toward the corner with $x_i=2$, which is its greatest element.
:::

There are 13 rooms. A computer search over all pairs $(\sigma,C)$ finds them, and you can confirm each one by hand.

| Size | Rooms $(\sigma,C)$ |
| --- | --- |
| 1 | $(\{200\},\{1\})$, $(\{020\},\{2\})$, $(\{002\},\{3\})$ |
| 2 | $(\{110,200\},\{1,2\})$, $(\{020,110\},\{1,2\})$, $(\{101,200\},\{1,3\})$, $(\{002,101\},\{1,3\})$ |
|  | $(\{011,101\},\{2,3\})$, $(\{002,101\},\{2,3\})$, $(\{011,110\},\{2,3\})$, $(\{020,110\},\{2,3\})$ |
| 3 | $(\{011,101,200\},\{1,2,3\})$, $(\{011,110,200\},\{1,2,3\})$ |

{span .classic-runin}`Check one room.` For $(\{110,200\},\{1,2\})$, the minima are $\min_1=110$ and $\min_2=200$. A point beating $110$ in $<_1$ must be $200$, and $200$ does not beat itself in $<_2$. So the set is dominant and the pair is a room.

{span .classic-runin}`Rooms of size one.` The room $(\{x\},\{i\})$ exists exactly when $x$ is the greatest element for $<_i$. That gives the three corners. The next section shows why.

{span .classic-runin}`The doors of one room.` The room $(\{110,200\},\{1,2\})$ has three doors. Removing $110$ gives $(\{200\},\{1,2\})$, removing $200$ gives $(\{110\},\{1,2\})$, and adding the index $3$ gives $(\{110,200\},\{1,2,3\})$. Each of the three is also a door of one other room.

:::{figure} assets/one-room.svg
:alt: The room with goods 110 and 200 and indices 1 and 2 in the middle, with three lines leaving it. Removing 200 leads through the door ({110}, {1, 2}) to the room ({020, 110}, {1, 2}). Removing 110 leads through the door ({200}, {1, 2}) to the room ({200}, {1}). Adding the index 3 leads through the door ({110, 200}, {1, 2, 3}) to the room ({011, 110, 200}, {1, 2, 3}).
:class: bw-wide

{span .classic-runin}`Figure 4.` The room $(\{110,200\},\{1,2\})$, its three doors, and the room on the far side of each. A box shows a room $(\sigma,C)$ with $\sigma$ above $C$.
:::

Doing the same for all 13 rooms gives 21 doors: the three outside doors $(\varnothing,\{i\})$ and 18 internal ones.

:::{figure} assets/building.svg
:alt: A diagram of 13 boxes, one for each room of the table, joined by 18 lines, one for each internal door. Every box has exactly three lines. The three rooms of size one sit at the corners, and from each of them one line leads out of the diagram to an outside door.
:class: bw-wide

{span .classic-runin}`Figure 5.` The building of the six-point example. Each line is a door, drawn between the rooms it belongs to. Every room has three doors, every internal door joins two rooms, and each outside door opens into one room. The next two sections prove that every building has this shape.
:::

## Outside doors

`````{tab-set}
````{tab-item} Mathematics
:sync: math

:::{prf:lemma} Outside doors
:label: lem-outside

For every $i\in I$, the pair $(\varnothing,\{i\})$ is an outside door, and every outside door has this form. It is a door of exactly one room, namely $(\{t_i\},\{i\})$, where $t_i$ is the greatest element of $T$ for $<_i$.
:::
````

````{tab-item} Lean
:sync: lean

- [`outsidedoor_singleton`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Scarf.lean#L248) {span .bw-lean-file}`Scarf.lean`
- [`exists_filter_isOutsideDoor_eq_singleton`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Scarf.lean#L1793) {span .bw-lean-file}`Scarf.lean`
````
`````

:::{div}
:class: bw-proof

{span .classic-runin}`Proof.` The empty set is dominant for any nonempty $C$, and a door with $\tau=\varnothing$ has $|D|=1$. A room having $(\varnothing,\{i\})$ as a door is either $(\varnothing,\{i\}-i)$, which is not a cell because the index set is empty, or $(\{x\},\{i\})$. The set $\{x\}$ is dominant for $\{i\}$ exactly when no $y$ satisfies $x<_i y$, that is, when $x=t_i$.
:::

## Internal doors

This lemma carries the combinatorial weight of the whole development. Its Lean proof is the longest single argument in `Scarf.lean`.

`````{tab-set}
````{tab-item} Mathematics
:sync: math

:::{prf:lemma} Internal doors
:label: lem-internal

An internal door is a door of exactly two rooms.
:::
````

````{tab-item} Lean
:sync: lean

- [`internal_door_two_rooms`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Scarf.lean#L951) {span .bw-lean-file}`Scarf.lean`
- [`isDominant_erase_iff_M_set_empty`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Scarf.lean#L308) {span .bw-lean-file}`Scarf.lean`
- [`isDominant_insert_iff_maximal_in_M_set`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Scarf.lean#L411) {span .bw-lean-file}`Scarf.lean`

The Lean proof follows this outline. `M_set` is $M_i$, `m_element` is $m_i$, and four lemmas `incident_room_eq_of_…` treat the four cases of empty or nonempty $M_a$ and $M_b$.
````
`````

:::{div}
:class: bw-proof

{span .classic-runin}`Proof.` Let $(\tau,D)$ be an internal door, so $|D|=|\tau|+1\ge2$. By {prf:ref}`lem-dominant` the map $k\mapsto\min_k\tau$ sends $D$ onto $\tau$. It has one more argument than values, so exactly one pair $a\ne b$ in $D$ has $\min_a\tau=\min_b\tau$, and the map is injective elsewhere.

A room with door $(\tau,D)$ is $(\tau,D-i)$ for some $i\in D$ or $(\tau+x,D)$ for some $x\notin\tau$. For $i\in\{a,b\}$ let
$$
M_i=\{y\in T:\ \min_k\tau<_k y\ \text{for all } k\in D-i\}.
$$

{span .classic-runin}`Removing an index.` If $i\notin\{a,b\}$, the minima over $D-i$ miss $\min_i\tau$, so they do not cover $\tau$ and $\tau$ is not dominant for $D-i$. If $i\in\{a,b\}$, the minima still cover $\tau$, and $\tau$ is dominant for $D-i$ exactly when $M_i=\varnothing$.

{span .classic-runin}`Adding a good.` For each $k$, $\min_k(\tau+x)$ is either $\min_k\tau$ or $x$. If $\tau+x$ is dominant for $D$, these minima must cover $\tau+x$, so $x$ is the new minimum for exactly one of $a,b$, say $a$, and for no other index. Then $x\in M_a$ and $x<_a\min_a\tau$. Dominance forces $x$ to be the greatest element of $M_a$ for $<_a$. Conversely that element works. So $(\tau+x,D)$ is a room exactly when $x=m_i$, the $<_i$-greatest element of a nonempty $M_i$, for some $i\in\{a,b\}$.

{span .classic-runin}`Counting.` Each of $a$ and $b$ contributes exactly one room: $(\tau,D-i)$ when $M_i$ is empty, and $(\tau+m_i,D)$ otherwise. The two rooms differ. A point of $M_a\cap M_b$ would beat $\tau$ in every order of $D$, so the two sets are disjoint and $m_a\ne m_b$.
:::

{span .classic-runin}`In the example.` Take the door $(\{110\},\{2,3\})$. Both $\min_2$ and $\min_3$ equal $110$, so $\{a,b\}=\{2,3\}$. The set $M_2$ is the set of points above $110$ in $<_3$, namely $\{200,011,101,002\}$. Its greatest element for $<_2$ is $011$. The set $M_3$ is the set of points above $110$ in $<_2$, namely $\{020\}$. The two rooms are $(\{011,110\},\{2,3\})$ and $(\{020,110\},\{2,3\})$, both in the table above.

:::{figure} assets/internal-door.svg
:alt: The six points of the triangle. The point 110 at the middle of the bottom edge is marked tau. A shaded region covers the four points 200, 101, 002 and 011 and is labeled M2, with 011 ringed as m2. A second shaded disc covers the corner 020 alone and is labeled M3, with 020 ringed as m3. Heavy segments join 110 to 011 and 110 to 020.
:width: 460px

{span .classic-runin}`Figure 6.` The door $(\{110\},\{2,3\})$, with $\tau=\{110\}$. The shaded sets are $M_2$ and $M_3$. The ringed points are $m_2=011$, the greatest element of $M_2$ for $<_2$, and $m_3=020$. The heavy segments are the two rooms $(\tau+m_2,D)$ and $(\tau+m_3,D)$.
:::

## Exercises

1. Show that every room has exactly $|I|$ doors, and that every door of a cell is itself a cell.

   :::{dropdown} Answer
   Removing a good from $\sigma$ or adding an index to $C$ keeps dominance by {prf:ref}`lem-dominant`. A room has $|\sigma|$ goods to remove and $|I|-|C|=|I|-|\sigma|$ indices to add, so $|I|$ moves in total, and different moves give different pairs.
   :::

2. In the six-point example, find the two rooms that have the door $(\{200\},\{1,3\})$. Use the proof of {prf:ref}`lem-internal`, then check the answer in Figure 5.

   :::{dropdown} Answer
   Here $\min_1=\min_3=200$, so $\{a,b\}=\{1,3\}$. The set $M_3$ is the set of points above $200$ in $<_1$, which is empty, so $(\{200\},\{1\})$ is a room. The set $M_1$ is the set of points above $200$ in $<_3$, namely $\{011,101,002\}$, whose $<_1$-greatest element is $101$. The second room is $(\{101,200\},\{1,3\})$.
   :::

3. Why does the six-point example need the lexicographic tie-break? What would go wrong with the order "compare the $i$-th coordinate only"?

   :::{dropdown} Answer
   Comparing one coordinate leaves ties, so it is a preorder and not a linear order. Then $\min_i\sigma$ need not be unique, and {prf:ref}`lem-dominant` fails. The Lean class `IndexedLOrder` asks for a `LinearOrder` for each index. Any tie-break that refines the coordinate comparison would do.
   :::

4. Show that if $(\tau,D)$ is a door of $(\sigma,C)$ then $(\sigma,C)$ is not a door of any cell.

   :::{dropdown} Answer
   $(\sigma,C)$ is a room, so $|C|-|\sigma|=0$, while a door of a cell has $|C|-|\sigma|=1$. In Lean this is `room_is_not_door`.
   :::
