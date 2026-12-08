---
title: Scarf's theorem
description: Colorings, colorful rooms, a walk from door to door, and the parity count that Lean checks.
numbering:
  enumerator: "2.%s"
---

:::{div}
:class: bw-classic-intro

Color the goods with the indices. Scarf's theorem says that some room is colorful: its goods carry exactly the colors of its index set. The informal proof is a walk through the building of [Chapter 1](./rooms-and-doors.md) that cannot get lost. The Lean proof replaces the walk by a parity count over the same rooms and doors.
:::

## Colorings

Keep the finite set $T$ with orders $<_i$ indexed by $I$ from [Chapter 1](./rooms-and-doors.md). A **coloring** is any map $c:T\to I$. For a cell $(\sigma,C)$ write $c(\sigma)$ for the set of colors used on $\sigma$.

`````{tab-set}
````{tab-item} Mathematics
:sync: math

:::{prf:definition} Colorful and nearly colorful cells
:label: def-colorful

A cell $(\sigma,C)$ is **colorful** if $c(\sigma)=C$. It is **nearly colorful** if exactly one index of $C$ is missing from $c(\sigma)$. That index is its **type**.
:::
````

````{tab-item} Lean
:sync: lean

- [`isColorful`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Scarf.lean#L1129) {span .bw-lean-file}`Scarf.lean`
- [`isNearlyColorful`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Scarf.lean#L1131) {span .bw-lean-file}`Scarf.lean`
- [`isTypedNC`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Scarf.lean#L1133) {span .bw-lean-file}`Scarf.lean`

```lean
def isColorful : Prop := IST.isCell σ C ∧ σ.image c = C
def isNearlyColorful : Prop :=
  IST.isCell σ C ∧ (C \ σ.image c).card = 1
def isTypedNC (i : I) (σ : Finset T) (C : Finset I) : Prop :=
  IST.isCell σ C ∧ (C \ σ.image c) = {i}
```
````
`````

A colorful cell is a room, because $|\sigma|\ge|c(\sigma)|=|C|\ge|\sigma|$. It then uses every color of $C$ exactly once.

`````{tab-set}
````{tab-item} Mathematics
:sync: math

:::{prf:theorem} Scarf
:label: thm-scarf

For every coloring $c:T\to I$ there is a colorful room. The number of colorful rooms is odd.
:::
````

````{tab-item} Lean
:sync: lean

- [`IndexedLOrder.Scarf`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Scarf.lean#L2164) {span .bw-lean-file}`Scarf.lean`

```lean
theorem Scarf : (IST.colorful c).Nonempty
```

Here `IST.colorful c` is the finite set of colorful pairs $(\sigma,C)$. The theorem assumes that $T$, $I$ are finite and nonempty.

The Lean statement records existence. Its proof establishes an odd count of incidences between colorful rooms and doors of one type, and that count equals the number of colorful rooms.
````
`````

## Four facts about colors

These lemmas follow Ivanov's notes, Lemmas 4 to 7. Each is a short count. Fix a coloring $c$.

`````{tab-set}
````{tab-item} Mathematics
:sync: math

:::{prf:lemma} Ends of the walk
:label: lem-ends

For every $i$ there is exactly one outside door of type $i$, namely $(\varnothing,\{i\})$. Every door of a colorful room is nearly colorful, and among them there is exactly one door of each type.
:::
````

````{tab-item} Lean
:sync: lean

- [`NC_of_outsidedoor`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Scarf.lean#L1192) {span .bw-lean-file}`Scarf.lean`
````
`````

:::{div}
:class: bw-proof

{span .classic-runin}`Proof.` The outside doors are the pairs $(\varnothing,\{i\})$, and the missing color of $(\varnothing,\{i\})$ is $i$. Let $(\sigma,C)$ be colorful, so $c$ is a bijection from $\sigma$ onto $C$. Removing $x$ from $\sigma$ gives a door of type $c(x)$. Adding $j\notin C$ gives a door of type $j$. These types run over $C$ and over $I\setminus C$ once each.
:::

`````{tab-set}
````{tab-item} Mathematics
:sync: math

:::{prf:lemma} Types are inherited
:label: lem-inherit

If a nearly colorful door $(\tau,D)$ is a door of the room $(\sigma,C)$, then $(\sigma,C)$ is either colorful or nearly colorful of the same type as $(\tau,D)$.
:::
````

````{tab-item} Lean
:sync: lean

- [`NC_or_C_of_door`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Scarf.lean#L1212) {span .bw-lean-file}`Scarf.lean`
````
`````

:::{div}
:class: bw-proof

{span .classic-runin}`Proof.` Passing from the door to the room adds a good or removes an index, so $C\setminus c(\sigma)\subseteq D\setminus c(\tau)$. The right side has one element. If the left side is empty the room is colorful. Otherwise both sides are the same single index.
:::

`````{tab-set}
````{tab-item} Mathematics
:sync: math

:::{prf:lemma} Two exits
:label: lem-two-exits

A nearly colorful room has exactly two nearly colorful doors.
:::
````

````{tab-item} Lean
:sync: lean

- [`card_of_NCcell`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Scarf.lean#L1316) {span .bw-lean-file}`Scarf.lean`
- [`doors_of_NCroom`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Scarf.lean#L1507) {span .bw-lean-file}`Scarf.lean`
````
`````

:::{div}
:class: bw-proof

{span .classic-runin}`Proof.` Let $i$ be the type. Since $|c(\sigma)|\le|\sigma|=|C|$ and $c(\sigma)$ covers all of $C$ but $i$, either two goods share a color or exactly one good has a color outside $C$.

{span .classic-runin}`Two goods share a color.` Say $c(x)=c(y)$ with $x\ne y$. Then $c(\sigma)=C-i$, and the nearly colorful doors are $(\sigma-x,C)$ and $(\sigma-y,C)$. Removing any other good loses a second color, and adding an index adds a second missing color.

{span .classic-runin}`One good has an outside color.` Then $c$ is injective on $\sigma$ and exactly one $y\in\sigma$ has $c(y)\notin C$. The nearly colorful doors are $(\sigma-y,C)$ and $(\sigma,C+c(y))$.
:::

(the-walk)=
## The walk through the building

Fix a color $i$. Lock every room and door except the colorful rooms and the nearly colorful rooms and doors of type $i$. Enter through the outside door $(\varnothing,\{i\})$.

1. By {prf:ref}`lem-outside`, the door leads into exactly one room. By {prf:ref}`lem-inherit`, that room is colorful or nearly colorful of type $i$.
2. If it is nearly colorful, {prf:ref}`lem-two-exits` gives exactly one other unlocked door. By {prf:ref}`lem-internal`, that door leads into exactly one other room.
3. Repeat.

The walk never revisits a room or a door, because each has at most two unlocked neighbors. It cannot leave through an outside door, because the only outside door of type $i$ is the entrance. There are finitely many rooms, so the walk stops, and it can stop only in a colorful room.

{span .classic-runin}`The six-point example.` Take the grid and orders of [Chapter 1](./rooms-and-doors.md#six-points) and color each point $x$ by the least $i$ with $x_i/2\le f(x/2)_i$, for the linear map $f$ of [Chapter 3](./brouwer.md#the-coloring). The colors are $c(002)=c(011)=c(020)=1$, $c(101)=c(200)=2$ and $c(110)=3$. The walk of type 1 is short.

:::{div}
:class: bw-compact-table

| Step | Cell $(\sigma,C)$ | Kind | $c(\sigma)$ | Next |
| --- | --- | --- | --- | --- |
| 1 | $(\varnothing,\{1\})$ | outside&nbsp;door | $\varnothing$ | the corner room for $<_1$ |
| 2 | $(\{200\},\{1\})$ | room,&nbsp;type&nbsp;1 | $\{2\}$ | color $2$ is outside $C$, so add index $2$ |
| 3 | $(\{200\},\{1,2\})$ | door,&nbsp;type&nbsp;1 | $\{2\}$ | the other room through this door |
| 4 | $(\{110,200\},\{1,2\})$ | room,&nbsp;type&nbsp;1 | $\{3,2\}$ | color $3$ is outside $C$, so add index $3$ |
| 5 | $(\{110,200\},\{1,2,3\})$ | door,&nbsp;type&nbsp;1 | $\{3,2\}$ | the other room through this door |
| 6 | $(\{011,110,200\},\{1,2,3\})$ | colorful&nbsp;room | $\{1,3,2\}$ | stop |
:::

:::{figure} assets/building-walk.svg
:alt: The building of the six-point example, with a small mark before each good for its color. Most rooms and doors are gray. A highlighted path with steps numbered 1 to 6 runs from the outside door of index 1 into the room ({200}, {1}), through a door into the room ({110, 200}, {1, 2}), and through a second door into the room ({011, 110, 200}, {1, 2, 3}), which has a heavy border.
:class: bw-wide

{span .classic-runin}`Figure 7.` The walk of type 1 in the building of [Chapter 1](./rooms-and-doors.md#six-points). Each good carries the mark of its color: a disc for color 1, a ring for color 2, a triangle for color 3. The locked rooms and doors are gray. The numbers are the steps of the table, and the room with the heavy border is colorful.
:::

On the grid of spacing $1/8$ there are three colorful rooms, A, B and C in [Figure 1](./index.md). The walks of types 1 and 2 end in A. The remaining two colorful rooms, B and C, are joined to each other by a path of nearly colorful rooms of type 1, and again by one of type 2. The walk of type 3 ends in C instead, and then A and B are paired. The total is odd, as the theorem predicts. [Chapter 6](./paths.md) proves that this pairing always happens.

:::{figure} assets/walk.svg
:alt: A triangle of 45 grid points marked by color. Numbers 1 to 6 mark rooms along the bottom edge from the left corner toward the middle, then a triangle just above the edge, which is the colorful room.
:width: 460px

{span .classic-runin}`Figure 8.` The walk of type 1 on the grid of spacing $1/8$. Rooms 1 to 5 lie on the bottom edge, and color 3 first appears in room 5. Room 6 is colorful.
:::

(parity)=
## The parity count in Lean

`````{tab-set}
````{tab-item} Mathematics
:sync: math

Lean does not follow the walk. It counts pairs. Fix $i$ and let $P$ be the set of pairs
$$
\bigl((\tau,D),(\sigma,C)\bigr)
$$
where $(\tau,D)$ is a nearly colorful door of type $i$ and a door of the room $(\sigma,C)$. Count $P$ in two ways.

{span .classic-runin}`Grouped by doors.` The outside door of type $i$ lies in exactly one pair, by {prf:ref}`lem-outside`. Every internal door lies in exactly two, by {prf:ref}`lem-internal`. So $|P|$ is odd.

{span .classic-runin}`Grouped by rooms.` A room in a pair is colorful or nearly colorful of type $i$, by {prf:ref}`lem-inherit`. A colorful room lies in exactly one pair, by {prf:ref}`lem-ends`. A nearly colorful room of type $i$ lies in exactly two, by {prf:ref}`lem-two-exits`. So $|P|$ has the parity of the number of colorful rooms.

Hence the number of colorful rooms is odd, and in particular it is not zero.
````

````{tab-item} Lean
:sync: lean

- [`doubleCountingSet`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Scarf.lean#L1787) {span .bw-lean-file}`Scarf.lean`
- [`exists_filter_isOutsideDoor_eq_singleton`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Scarf.lean#L1793) {span .bw-lean-file}`Scarf.lean`
- [`card_internalDoor_fiber_eq_two`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Scarf.lean#L1919) {span .bw-lean-file}`Scarf.lean`
- [`card_doubleCountingSet_fiber_eq_two`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Scarf.lean#L2046) {span .bw-lean-file}`Scarf.lean`
- [`odd_card_filter_isColorful`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Scarf.lean#L2149) {span .bw-lean-file}`Scarf.lean`

```lean
abbrev doubleCountingSet (i : I) :=
  Finset.filter
    (fun x : (Finset T × Finset I) × (Finset T × Finset I) =>
    isTypedNC c i x.1.1 x.1.2 ∧ isDoorof x.1.1 x.1.2 x.2.1 x.2.2) univ
```

The set `doubleCountingSet c i` is $P$, taken inside all pairs of pairs of finite sets, which is a finite type. The last step is the arithmetic fact that $a+b=c+d$ with $a$ odd and $b,d$ even forces $c$ to be odd.
````
`````

## Exercises

1. Follow the walk of type 2 on the six-point grid. Where does it end?

   :::{dropdown} Answer
   $(\varnothing,\{2\})\to(\{020\},\{2\})\to(\{020\},\{1,2\})\to(\{020,110\},\{1,2\})\to(\{020,110\},\{1,2,3\})\to(\{020,110\},\{2,3\})\to(\{110\},\{2,3\})\to(\{011,110\},\{2,3\})\to(\{011,110\},\{1,2,3\})\to(\{011,110,200\},\{1,2,3\})$. It ends in the same colorful room as the walk of type 1. Note the move from step 5 to step 6, which removes the index $1$ instead of adding a good.
   :::

2. Why can the walk not end at a second outside door?

   :::{dropdown} Answer
   By {prf:ref}`lem-inherit`, every door on the walk has type $i$. The only outside door of type $i$ is $(\varnothing,\{i\})$, the entrance, and the walk never returns to a vertex it has used.
   :::

3. Show that a nearly colorful cell is never colorful, so {prf:ref}`lem-two-exits` applies to every nearly colorful room.

   :::{dropdown} Answer
   A colorful cell has $C\setminus c(\sigma)=\varnothing$, while a nearly colorful one has $|C\setminus c(\sigma)|=1$. In Lean this is `not_colorful_of_TypedNC`.
   :::

4. Find a coloring of the six-point grid with exactly three colorful rooms.

   :::{dropdown} Answer
   Color $200$ with $3$, color $110$ and $101$ with $2$, and the other three points with $1$. The colorful rooms are $(\{020,110\},\{1,2\})$, $(\{011,101,200\},\{1,2,3\})$ and $(\{011,110,200\},\{1,2,3\})$. A computer check of all $3^6=729$ colorings finds 1, 3, 5, 7 or 9 colorful rooms, always an odd number.
   :::
