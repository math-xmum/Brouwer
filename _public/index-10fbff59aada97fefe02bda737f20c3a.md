---
title: Scarf, Brouwer and Nash in Lean
description: A guided reading of a Lean formalization that proves Brouwer's fixed-point theorem and the existence of Nash equilibria from Scarf's combinatorial theorem.
---

:::::{div}
:class: bw-home

::::{div}
:class: bw-home-lead

**A Lean 4 formalization · read as a short course**

Every continuous map of a simplex to itself has a fixed point, and every finite game has a mixed Nash equilibrium. The proof checked in this repository never uses triangulations or homology. It uses a counting argument about linear orders on a finite set, due to Herbert Scarf, then a limit, a retraction, and Nash's map.

:::{div}
:class: bw-actions

[Start with rooms and doors](./rooms-and-doors.md) [Read the Lean guide](./lean-guide.md)
:::
::::

::::{div}
:class: bw-home-current

(what-is-proved)=
## What is proved

All four steps are checked by Lean against Mathlib, with no `sorry` and no axioms beyond the standard three. Each chapter states a result in ordinary mathematics, proves it, and names the Lean declaration that checks it.

[See the chain of results](#the-chain) [Check the axioms](./lean-guide.md#trust)
::::

:::{figure} assets/colorful-rooms.svg
:alt: A triangle with 45 grid points marked by three shapes for three colors. Three small triangles near the middle, labeled A, B and C, each join points of all three colors. A cross close to them marks the fixed point.
:width: 460px

{span .classic-runin}`Figure 1.` Grid points of spacing $1/8$ colored by the rule of the Brouwer proof for a linear map of the triangle. The three outlined triangles are the colorful rooms. The cross is the fixed point. [How the colors are chosen](./brouwer.md#the-coloring)
:::

:::::

(the-chain)=
## The chain of results

:::{div}
:class: bw-milestones

- **Scarf's theorem.** For finitely many linear orders on a finite set and any coloring of its elements, some room is colorful. [Chapter 1](./rooms-and-doors.md) · [Chapter 2](./scarf.md) · `IndexedLOrder.Scarf`
- **Brouwer on a simplex.** A continuous self-map of the standard simplex has a fixed point. Colorful rooms on finer and finer grids close in on it. [Chapter 3](./brouwer.md) · `Brouwer`
- **Brouwer on a product of simplices.** A retraction from one large simplex carries the theorem to products. [Chapter 4](./products.md) · `Brouwer_Product`
- **Nash's theorem.** A fixed point of Nash's improvement map is a mixed equilibrium. [Chapter 5](./nash.md) · `ExistsNashEq`
:::

A side branch formalizes the path structure behind Scarf's theorem and his original language of primitive sets. The main chain does not depend on it. [Chapter 6](./paths.md)

## How to read this site

::::{grid} 1
:class: bw-reading-links

:::{card} 1 · Rooms and doors
:link: ./rooms-and-doors.md

Linear orders, dominant sets, and a six-point example worked out completely.
:::

:::{card} 2 · Scarf's theorem
:link: ./scarf.md

Colorings, a walk from door to door, and the parity count that Lean checks.
:::

:::{card} 3 · Brouwer's theorem
:link: ./brouwer.md

Grids, a coloring rule, size bounds for rooms, and the limit.
:::

:::{card} 4 · Products of simplices
:link: ./products.md

An embedding, a continuous push, and a retraction.
:::

:::{card} 5 · Nash equilibria
:link: ./nash.md

Mixed strategies, Nash's map, and why its fixed points are equilibria.
:::

:::{card} 6 · Paths and primitive sets
:link: ./paths.md

The room–door graph, its paths and cycles, and Scarf's replacement step.
:::

:::{card} Reading the Lean code
:link: ./lean-guide.md

Build instructions, a dictionary from the mathematics to Lean names, and the axiom audit.
:::

::::

Each statement has two tabs. **Mathematics** shows it as a mathematician would write it; **Lean** shows the declarations that check it, their source, and how the formal version differs. Choosing a tab switches every statement on the page. Each chapter ends with exercises. Their answers are folded under each question. The worked examples come from a short Python script that repeats the Lean construction on small grids. {span .bw-sources}`[Example script](https://github.com/math-xmum/Brouwer/blob/main/site/scripts/scarf_example.py)`

:::{div}
:class: bw-colophon

The formalization follows Nikolai V. Ivanov's notes *Beyond Sperner's lemma*, which recast the proof of Scarf and of Petri and Voorneveld for an arbitrary family of orders. Yuwei Lyu and Kai Li describe it in *Formalizing Scarf, Brouwer, and Nash in Lean*. Source links point to commit `7ad618b`, built with Lean and Mathlib 4.35. {span .bw-sources}`[Repository](https://github.com/math-xmum/Brouwer) · [Paper, arXiv:2607.05987](https://arxiv.org/abs/2607.05987) · [Ivanov's notes](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Beyond%20Sperner's%20lemma.pdf)`
:::
