# Game Theory Formalization in Lean

This repository proves that every finite game with at least one player and
nonempty pure strategy sets has a mixed Nash equilibrium. The proof goes from
Scarf's colorful-room theorem to Brouwer's fixed-point theorem on a simplex,
then to the product of simplices that represents mixed strategy profiles.

Yuwei Lyu and Kai Li describe the formalization in the accompanying paper,
[*Formalizing Scarf, Brouwer, and Nash in Lean*](https://arxiv.org/abs/2607.05987).

**[Read the course site](https://math-xmum.github.io/Brouwer/)** for a guided
reading of the proof, with worked examples, exercises and links from each
result to the Lean declaration that checks it.

## Build

Install Lean through `elan` and run these commands from the repository root.

```sh
lake exe cache get
lake build
```

The project uses Lean `v4.35.0` and Mathlib `v4.35.0`. The
[toolchain](lean-toolchain) and [Lake manifest](lake-manifest.json) pin the
compiler and dependencies. The first command retrieves precompiled Mathlib
dependencies. The default build checks the full library and the
[API examples](Gametheory/Examples/ScarfPrimitive.lean).

## Main results

| Lean declaration | Result |
| --- | --- |
| [`IndexedLOrder.Scarf`](Gametheory/Scarf.lean#L2164) | Existence of a colorful room for the indexed-order coloring. |
| [`Brouwer`](Gametheory/Brouwer.lean#L737) | Every continuous self-map of a nonempty finite-dimensional standard simplex has a fixed point. |
| [`Brouwer_Product`](Gametheory/Brouwer_product.lean#L664) | The fixed-point theorem for a nonempty finite product of standard simplices, via a retraction from one simplex. |
| [`ExistsNashEq`](Gametheory/Nash.lean#L488) | Existence of a mixed Nash equilibrium for `FinGame`. |

Mixed strategies use [`Gametheory.finiteSimplex`](Gametheory/Simplex.lean),
the set of nonnegative coordinate vectors whose entries sum to one.

```lean
import GameTheory

example (G : FinGame) : ∃ σ : G.mixedS, G.mixedNashEquilibrium σ :=
  ExistsNashEq G
```

## Scarf graphs and primitive sets

[`ScarfPath.component_structure`](Gametheory/ScarfPath.lean#L578)
gives spanning paths or cycles in the fixed-color room–door graph.
[`Primitive.Trace.nonempty`](Gametheory/Primitive.lean#L1515) gives a classical
graph walk from the slack boundary to a fully colored primitive set. The
proofs of Brouwer and Nash use the colorful-room existence theorem.
The [interface guide](docs/repository-guide/scarf-primitive.md) covers the graph,
replacement steps, and coordinate models.

## Axiom audit

Run `lake env lean Gametheory/AxiomAudit.lean` to print the axioms used by the
16 audited declarations. They depend only on `propext`, `Classical.choice`,
and `Quot.sound`. GitHub Actions also replays these declarations and their
dependencies with the Nanoda checker bundled with Lean. The
[build and theorem guide](ARTIFACT.md) lists the audited declarations and
their source locations.

## Course site

The [`site`](site) folder holds the MyST source of the course site. Each push
to `main` that changes it rebuilds the site and publishes it to the `gh-pages`
branch, which GitHub Pages serves. The [site guide](site/README.md) explains
how to preview it locally and regenerate its figures.

## References

- N. V. Ivanov, [*Beyond Sperner's Lemma*](Beyond%20Sperner%27s%20lemma.pdf).
- J. F. Nash, “Non-Cooperative Games,” *Annals of Mathematics* (1951).
