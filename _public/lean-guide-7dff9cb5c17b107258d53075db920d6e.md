---
title: Reading the Lean code
description: How to build the project, how its modules fit together, a dictionary from the mathematics to Lean names, and what the axiom audit checks.
---

:::{div}
:class: bw-classic-intro

This page is for readers who want to open the source. It explains how to build and check the project, which file holds which chapter, how the notation of this site maps to Lean names, and where the Lean conventions differ from the mathematics as written here.
:::

## Build and check

Install Lean through `elan`, then run these commands from the repository root. The first command downloads precompiled Mathlib files. The second checks every proof in the library, the client examples and the axiom audit.

```sh
git clone https://github.com/math-xmum/Brouwer.git
cd Brouwer
lake exe cache get
lake build
```

The project pins Lean and Mathlib `v4.35.0` in `lean-toolchain` and `lake-manifest.json`. A successful build ends with `Build completed successfully`. The smallest client of the main theorem is

```lean
import GameTheory

example (G : FinGame) : ∃ σ : G.mixedS, G.mixedNashEquilibrium σ :=
  ExistsNashEq G
```

{span .bw-sources}`[README](https://github.com/math-xmum/Brouwer#readme) · [Build and theorem guide](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/ARTIFACT.md)`

## Module map

The main chain runs through five files. Each imports the one before it.

```text
Scarf.lean ← ScarfPath.lean ← Brouwer.lean
           ← Brouwer_product.lean ← Nash.lean
```

| File | Lines | Contents | Chapter |
| --- | ---: | --- | --- |
| `Simplex.lean` | 146 | `finiteSimplex`, pure strategies, the weighted-average inequality | [3](./brouwer.md), [5](./nash.md) |
| `Scarf.lean` | 2175 | dominance, rooms and doors, colorings, the parity count, `Scarf` | [1](./rooms-and-doors.md), [2](./scarf.md) |
| `PathComponents.lean` | 296 | graphs of maximum degree two | [6](./paths.md) |
| `ScarfPath.lean` | 601 | the graph $G_i$ and its components | [6](./paths.md) |
| `Primitive.lean` | 2402 | primitive sets, replacement steps, traces, coordinate model | [6](./paths.md) |
| `Brouwer.lean` | 821 | grid, orders, coloring, size bounds, the limit, `Brouwer` | [3](./brouwer.md) |
| `Brouwer_product.lean` | 680 | flat indices, embedding, push, retraction, `Brouwer_Product` | [4](./products.md) |
| `Nash.lean` | 595 | games, mixed payoffs, Nash's map, `ExistsNashEq` | [5](./nash.md) |
| `AxiomAudit.lean` | 31 | `#print axioms` for the main declarations | [below](#trust) |

`Brouwer.lean` imports `ScarfPath.lean`, but the Brouwer and Nash proofs use only `IndexedLOrder.Scarf`. The path and primitive-set results form a side branch that the default build also checks.

## A dictionary

| On this site | In Lean |
| --- | --- |
| goods $T$, indices $I$, orders $<_i$ | `T`, `I`, `[IST : IndexedLOrder I T]` |
| $x<_i y$, $x\le_i y$ | `x <[i] y`, `x ≤[i] y` |
| $\sigma$ dominant for $C$ | `IST.isDominant σ C` |
| cell, room, door | `isCell σ C`, `isRoom σ C`, `isDoor σ C` |
| $(\tau,D)$ is a door of $(\sigma,C)$ | `isDoorof τ D σ C` |
| coloring $c$, colorful, nearly colorful of type $i$ | `c : T → I`, `isColorful c σ C`, `isTypedNC c i σ C` |
| standard simplex $\Delta$ on $n$ coordinates | `finiteSimplex ℝ (Fin n)` |
| grid $T_l$, point $x/l$ | `TT n l`, `TTtostdSimplex x` |
| coloring of the grid | `Fcolor f x` |
| product $\prod_i\Delta_{n_i}$, large simplex $\Delta_N$ | `ProductSimplices card`, `BigSimplex card` |
| embedding $e$, retraction $p$ | `embed_from_product`, `project_to_product` |
| expected payoff $u_i(\sigma)$ | `G.mixed_g i σ` |
| $(\tau,\sigma_{-i})$ | `Function.update σ i τ` |
| numerator $\sigma_i(a)+\varphi_i(a)$, Nash's map $N$ | `g_function i σ a`, `nash_map G` |
| graph $G_i$ | `ScarfPath.graph c i` |
| $T\sqcup I$, primitive set | `Primitive.ExtendedGoods T I`, `Primitive.IsPrimitive X` |

## Conventions that differ

{span .classic-runin}`Indices.` Lean indexes coordinates and players by `Fin n`, which starts at $0$. The site counts from $1$.

{span .classic-runin}`Dimension.` In `Brouwer.lean`, `n` is the number of coordinates, so the simplex has dimension $n-1$. Ivanov's notes use $n+1$ coordinates.

{span .classic-runin}`Grid units.` The grid `TT n l` has integer coordinates summing to `l`. The size bounds are stated in these units and divided by `l` only in the limit.

{span .classic-runin}`Cells.` Lean's `isCell` is just `isDominant`. Ivanov also asks for $C$ to be nonempty, which follows from dominance once $T$ is nonempty.

{span .classic-runin}`Choices.` The coloring `Fcolor`, the rooms `room_seq` and the subsequences `gpkg` and `hpkg` are chosen with `Classical.choice`. Scarf's argument is an algorithm, but the formal proof of Brouwer's theorem is not constructive, and it could not be: a continuous map need not have a computable fixed point.

{span .classic-runin}`Old names.` The path and primitive-set interfaces were renamed into the namespaces `ScarfPath` and `Primitive`. A migration table lists the old names. {span .bw-sources}`[Migration table](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/docs/repository-guide/scarf-primitive-renames.md)`

(trust)=
## What the axiom audit checks

`AxiomAudit.lean` prints the axioms behind 16 principal declarations, from `IndexedLOrder.internal_door_two_rooms` to `ExistsNashEq`. Run it on its own with

```sh
lake env lean Gametheory/AxiomAudit.lean
```

Every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean's logic as used throughout Mathlib. The proof files contain no active `sorry` or `admit`, and they declare no custom `axiom`, `unsafe` or `opaque` command. The occurrences of the word `sorry` in `Nash.lean` sit inside commented-out experiments.

GitHub Actions builds the project on every push to `main` and replays the audited declarations, with their dependencies, through Nanoda, an independent type checker bundled with Lean. It fails on any axiom outside the three above. {span .bw-sources}`[Axiom audit](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/AxiomAudit.lean) · [Workflow](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/.github/workflows/lean.yml)`

## Exploring the proofs

Open the project in an editor with the Lean extension and put the cursor inside a proof to see the goal at each step. A few commands help when reading.

```lean
#check @IndexedLOrder.Scarf   -- the statement, implicit arguments too
#print axioms Brouwer         -- the axioms it depends on
example : True := by
  have := @size_bound_in      -- a lemma in a scratch proof
  trivial
```

A good order for a first reading is `Scarf.lean` through the definitions and `internal_door_two_rooms`, then the end of the file from `doubleCountingSet` to `Scarf`, then `Brouwer.lean` from `size_bound_key` to the end. The proofs of `Brouwer_Product` and `ExistsNashEq` are short and read well once their lemmas are known.

## Main declarations

:::{div}
:class: bw-compact-table

| Result | Declaration | Source |
| --- | --- | --- |
| Shape of a dominant set | `IndexedLOrder.keylemma_of_dominant` | [Scarf.lean:138](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Scarf.lean#L138) |
| Internal doors | `IndexedLOrder.internal_door_two_rooms` | [Scarf.lean:951](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Scarf.lean#L951) |
| Parity of colorful incidences | `IndexedLOrder.odd_card_filter_isColorful` | [Scarf.lean:2149](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Scarf.lean#L2149) |
| Scarf's theorem | `IndexedLOrder.Scarf` | [Scarf.lean:2164](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Scarf.lean#L2164) |
| Size bounds | `size_bound_in`, `size_bound_out` | [Brouwer.lean:210](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Brouwer.lean#L210) |
| Brouwer on a simplex | `Brouwer` | [Brouwer.lean:737](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Brouwer.lean#L737) |
| Retraction | `project_embed_id` | [Brouwer_product.lean:421](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Brouwer_product.lean#L421) |
| Brouwer on a product | `Brouwer_Product` | [Brouwer_product.lean:664](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Brouwer_product.lean#L664) |
| Nash's theorem | `ExistsNashEq` | [Nash.lean:488](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Nash.lean#L488) |
| Components of $G_i$ | `ScarfPath.component_structure` | [ScarfPath.lean:578](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/ScarfPath.lean#L578) |
| Replacement step | `Primitive.IsPrimitive.erase_replacement` | [Primitive.lean:656](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Primitive.lean#L656) |
| Trace to a fully colored set | `Primitive.Trace.nonempty` | [Primitive.lean:1515](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Primitive.lean#L1515) |
:::
