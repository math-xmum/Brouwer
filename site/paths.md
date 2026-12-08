---
title: Paths and primitive sets
description: The room–door graph of a fixed type, its paths and cycles, and Scarf's language of primitive sets and replacement steps.
numbering:
  enumerator: "6.%s"
---

:::{div}
:class: bw-classic-intro

The parity count of [Chapter 2](./scarf.md#parity) proves Scarf's theorem without following any path. A separate branch of the formalization makes the path visible. It builds the graph of rooms and doors of one type, shows that its components are paths and cycles, and translates the picture into Scarf's original language of primitive sets. The Brouwer and Nash proofs do not depend on this branch.
:::

## The graph of one type

`````{tab-set}
````{tab-item} Mathematics
:sync: math

Fix a coloring $c$ and an index $i$. The graph $G_i$ has as vertices

- the colorful rooms,
- the nearly colorful rooms of type $i$, and
- the nearly colorful doors of type $i$.

A room and a door are joined by an edge when the door is a door of the room. There are no other edges.
````

````{tab-item} Lean
:sync: lean

- [`ScarfPath.IsVertex`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/ScarfPath.lean#L31) {span .bw-lean-file}`ScarfPath.lean`
- [`ScarfPath.Edge`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/ScarfPath.lean#L35) {span .bw-lean-file}`ScarfPath.lean`
- [`ScarfPath.graph`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/ScarfPath.lean#L95) {span .bw-lean-file}`ScarfPath.lean`

In Lean the vertex type is `ScarfPath.Cell T I`, which is all pairs of finite sets. The pairs that are not vertices are isolated, so they do not affect the components that matter.
````
`````

`````{tab-set}
````{tab-item} Mathematics
:sync: math

:::{prf:theorem} Degrees
:label: thm-degrees

Every vertex of $G_i$ has degree $1$ or $2$. A vertex has degree $1$ exactly when it is the outside door $(\varnothing,\{i\})$ or a colorful room.
:::
````

````{tab-item} Lean
:sync: lean

- [`ScarfPath.degree_characterization`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/ScarfPath.lean#L485) {span .bw-lean-file}`ScarfPath.lean`
- [`ScarfPath.degree_le_two`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/ScarfPath.lean#L589) {span .bw-lean-file}`ScarfPath.lean`
- [`ScarfPath.isEndpoint_iff`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/ScarfPath.lean#L595) {span .bw-lean-file}`ScarfPath.lean`
````
`````

:::{div}
:class: bw-proof

{span .classic-runin}`Proof.` This collects the lemmas of Chapters 1 and 2. The outside door lies in one room ({prf:ref}`lem-outside`), and that room is a vertex ({prf:ref}`lem-inherit`). An internal door lies in two rooms ({prf:ref}`lem-internal`), both vertices. A colorful room has one door of type $i$ ({prf:ref}`lem-ends`). A nearly colorful room of type $i$ has two nearly colorful doors ({prf:ref}`lem-two-exits`), both of type $i$.
:::

## Paths and cycles

A finite graph in which every vertex has degree at most $2$ splits into components, and each component is a path or a cycle. The formalization proves this once for an arbitrary finite simple graph, in `PathComponents.lean`, and applies it to $G_i$.

`````{tab-set}
````{tab-item} Mathematics
:sync: math

:::{prf:theorem} Component structure
:label: thm-components

Every component of $G_i$ is spanned by a path or a cycle. The ends of the paths are the colorful rooms and the outside door $(\varnothing,\{i\})$.
:::
````

````{tab-item} Lean
:sync: lean

- [`PathComponents.components_have_spanning_paths_or_cycles_of_degree_le_two`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/PathComponents.lean#L237) {span .bw-lean-file}`PathComponents.lean`
- [`ScarfPath.ComponentStructure`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/ScarfPath.lean#L537) {span .bw-lean-file}`ScarfPath.lean`
- [`ScarfPath.component_structure`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/ScarfPath.lean#L578) {span .bw-lean-file}`ScarfPath.lean`

`ComponentHasSpanningPath` means that a path visits every vertex of the component. It does not claim that the path uses every edge.
````
`````

So the component of the outside door is a path ending in a colorful room. Every other colorful room is the end of a path whose other end is again a colorful room. The colorful rooms other than the one reached from outside come in pairs, which is a second proof that their number is odd.

{span .classic-runin}`In the running example.` On the grid of spacing $1/8$ the colorful rooms are A, B and C of [Figure 1](./index.md). In $G_1$ and in $G_2$ the outside door leads to A, and B and C are the two ends of one path. In $G_3$ the outside door leads to C, and A and B are joined by a path through a single door. The pairing depends on the type.

## Primitive sets

Scarf did not separate goods from indices. He added one **slack element** for each index and worked with subsets of the enlarged set $T\sqcup I$. In the coordinate picture, the slack element of $i$ is a point with $i$-th coordinate $0$ and every other coordinate larger than any coordinate of a good, so it sits at the bottom of $<_i$ and at the top of every other order.

A pair $(\sigma,C)$ is encoded as the set $\sigma\cup(I\setminus C)$: the goods, together with the slack elements of the missing indices. Conversely a set $X\subseteq T\sqcup I$ has goods $X\cap T$ and missing colors $I\setminus X$.

`````{tab-set}
````{tab-item} Mathematics
:sync: math

:::{prf:definition} Primitive set
:label: def-primitive

A set $X\subseteq T\sqcup I$ is **primitive** if $|X|=|I|$ and its goods are dominant for its missing colors. It is **almost primitive** if it has $|I|-1$ elements and lies in a primitive set.
:::
````

````{tab-item} Lean
:sync: lean

- [`Primitive.ExtendedGoods`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Primitive.lean#L18) {span .bw-lean-file}`Primitive.lean`
- [`Primitive.toPrimitiveSet`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Primitive.lean#L22) {span .bw-lean-file}`Primitive.lean`
- [`Primitive.IsPrimitive`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Primitive.lean#L201) {span .bw-lean-file}`Primitive.lean`
- [`Primitive.isPrimitive_toPrimitiveSet_iff_room`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Primitive.lean#L257) {span .bw-lean-file}`Primitive.lean`
````
`````

`````{tab-set}
````{tab-item} Mathematics
:sync: math

The dictionary is exact. Rooms correspond to primitive sets, doors to almost primitive sets, and "door of" to inclusion. Extend the coloring by $c(i)=i$ on slack elements. A primitive set is **fully colored**, $c(X)=I$, exactly when its room is colorful. The outside door $(\varnothing,\{i\})$ becomes the slack boundary $I-i$.
````

````{tab-item} Lean
:sync: lean

- [`Primitive.extendedColoring`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Primitive.lean#L1002) {span .bw-lean-file}`Primitive.lean`
- [`Primitive.IsFullyColored`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Primitive.lean#L1073) {span .bw-lean-file}`Primitive.lean`
- [`Primitive.full_color_primitive_iff_colorful_associated_room`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Primitive.lean#L1082) {span .bw-lean-file}`Primitive.lean`
- [`Primitive.slackBoundary`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Primitive.lean#L710) {span .bw-lean-file}`Primitive.lean`
````
`````

## The replacement step

The advantage of primitive sets is that both kinds of door move become one move: remove an element. Removing a good is the first kind. Removing a slack element is adding an index, the second kind.

`````{tab-set}
````{tab-item} Mathematics
:sync: math

:::{prf:theorem} Scarf's replacement step
:label: thm-replacement

Let $X$ be primitive and $x\in X$. Either $X-x$ contains no goods, or there is exactly one $y\notin X$ such that $X-x+y$ is primitive.
:::
````

````{tab-item} Lean
:sync: lean

- [`Primitive.IsPrimitive.erase_replacement`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Primitive.lean#L656) {span .bw-lean-file}`Primitive.lean`
- [`Primitive.ReplacementStep`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Primitive.lean#L940) {span .bw-lean-file}`Primitive.lean`
- [`Primitive.SplitStep`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Primitive.lean#L1319) {span .bw-lean-file}`Primitive.lean`

```lean
theorem IsPrimitive.erase_replacement
    {X : Finset (ExtendedGoods T I)} (hX : IsPrimitiveNative X)
    {x : ExtendedGoods T I} (hx : x ∈ X) :
    ¬ (goods (X.erase x)).Nonempty ∨
      ∃! y : ExtendedGoods T I,
        y ∉ X ∧ IsPrimitiveNative (insert y (X.erase x))
```
````
`````

This is {prf:ref}`lem-outside` and {prf:ref}`lem-internal` in one statement. When $X-x$ has no goods it is a slack boundary $I-i$, which lies in only one primitive set.

Scarf's algorithm starts from $I-i$, enters the unique primitive set containing it, and repeats replacement steps while $c(X)=I-i$. Split each step $X\to X-x\to X-x+y$ into its two halves. The resulting sequence alternates between primitive and almost primitive sets, and under the dictionary it is exactly the walk of [Chapter 2](./scarf.md#the-walk) in $G_i$.

## Traces

`````{tab-set}
````{tab-item} Mathematics
:sync: math

A trace is a fully colored primitive set together with a walk in $G_i$ from the slack boundary to it. Its existence comes from {prf:ref}`thm-components`: the component of the boundary is a path, and its other end is fully colored.
````

````{tab-item} Lean
:sync: lean

- [`Primitive.Trace`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Primitive.lean#L1415) {span .bw-lean-file}`Primitive.lean`
- [`Primitive.Trace.nonempty`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Primitive.lean#L1515) {span .bw-lean-file}`Primitive.lean`
- [`Primitive.exists_fullyColored`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Primitive.lean#L1583) {span .bw-lean-file}`Primitive.lean`

```lean
structure Trace (c : T → I) (i : I) where
  terminal : Finset (ExtendedGoods T I)
  terminal_fullyColored : IsFullyColored c terminal
  walk : (ScarfPath.graph c i).Walk
    (cell (slackBoundary i)) (cell terminal)

theorem Trace.nonempty (c : T → I) (i : I) : Nonempty (Trace c i)
```

An optional `Primitive.Coordinate` section builds Scarf's coordinate model: orders defined by real coordinates of the goods, slack vectors with large entries, and the replacement step in that model. {span .bw-sources}`[Interface guide](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/docs/repository-guide/scarf-primitive.md) · [Client examples](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Examples/ScarfPrimitive.lean)`
````
`````

Three limits of the Lean statement are worth knowing.

1. The witness is classical. The theorem returns `Nonempty`, not an algorithm.
2. A trace stores a walk in the graph, not a list of replacement steps.
3. The walk is not asserted to be free of backtracking.

## Exercises

1. Encode the room $(\{110,200\},\{1,2\})$ of the six-point example as a primitive set, and list the primitive sets one replacement step away.

   :::{dropdown} Answer
   It is $\{110,200,s_3\}$, where $s_3$ is the slack element of index $3$. Removing $s_3$ gives the door $(\{110,200\},\{1,2,3\})$, whose other room is $(\{011,110,200\},\{1,2,3\})$, so $\{011,110,200\}$. Removing $110$ gives the door $(\{200\},\{1,2\})$, whose other room is $(\{200\},\{1\})$, so $\{200,s_2,s_3\}$. Removing $200$ gives the door $(\{110\},\{1,2\})$. Its other room is $(\{020,110\},\{1,2\})$, so $\{020,110,s_3\}$.
   :::

2. Why does a degree bound of $2$ give paths and cycles but not, by itself, an odd number of colorful rooms?

   :::{dropdown} Answer
   The degree bound alone allows any even number of degree-one vertices. Oddness also needs the endpoint classification: the degree-one vertices are the colorful rooms and exactly one more vertex, the outside door. The number of path ends is even, so the number of colorful rooms is odd.
   :::
