# Build and theorem guide

The Lean development proves Nash equilibrium existence for finite games via
Scarf's combinatorial theorem and Brouwer's fixed-point theorem.

## Environment and one-command check

- Lean: 4.35.0 (`lean-toolchain`)
- Mathlib: 4.35.0, revision
  `56a005855ea17e0b0958f73ec801ae140b0a1679` (`lake-manifest.json`)

Install Lean through `elan`. On a fresh checkout, Lake fetches the pinned
dependencies in `lake-manifest.json`.

From the repository root, run:

```sh
lake exe cache get
lake build
```

The first command retrieves precompiled Mathlib dependencies and requires
network access. It does not replace compilation of this project's Lean
sources. Without that cache, `lake build` also builds missing dependencies
from source, which takes substantially longer.

The default target explicitly builds `GameTheory.lean`, every proof-bearing
module listed below, and `Gametheory/AxiomAudit.lean`.  A successful build
ends with `Build completed successfully`.  When the axiom-audit module is
elaborated, every principal endpoint reports only `propext`,
`Classical.choice`, and `Quot.sound`.

To rerun the trust-boundary report even after an incremental build, use:

```sh
lake env lean Gametheory/AxiomAudit.lean
```

## Main declarations

See the [API guide](docs/repository-guide/scarf-primitive.md) for examples and the
[migration table](docs/repository-guide/scarf-primitive-renames.md) for former
declaration names.

| Result or interface | Checked declaration(s) | Source anchor |
|---|---|---|
| Standard simplex, pure strategies, and weighted-average inequality | `Gametheory.finiteSimplex`, `stdSimplex.pure`, `stdSimplex.wsum_magic_ineq` | `Gametheory/Simplex.lean:6`, `Gametheory/Simplex.lean:46`, `Gametheory/Simplex.lean:84` |
| Dominance cardinality | `IndexedLOrder.keylemma_of_dominant`, `IndexedLOrder.card_le_of_isDominant` | `Gametheory/Scarf.lean:138`, `Gametheory/Scarf.lean:159` |
| Exact outside and internal door fibers | `IndexedLOrder.exists_filter_isOutsideDoor_eq_singleton`, `IndexedLOrder.internal_door_two_rooms` | `Gametheory/Scarf.lean:1793`, `Gametheory/Scarf.lean:951` |
| Typed colorful-incidence parity | `IndexedLOrder.odd_card_filter_isColorful` | `Gametheory/Scarf.lean:2149` |
| Scarf certificate | `IndexedLOrder.Scarf` | `Gametheory/Scarf.lean:2164` |
| Fixed-color degree classification | `ScarfPath.degree_characterization` | `Gametheory/ScarfPath.lean:485` |
| Generic degree-two components and the fixed-color instance | `PathComponents.components_have_spanning_paths_or_cycles_of_degree_le_two`, `ScarfPath.component_structure` | `Gametheory/PathComponents.lean:237`, `Gametheory/ScarfPath.lean:578` |
| Primitive encoding and native definition | `Primitive.toPrimitiveSet`, `Primitive.IsPrimitive`, `Primitive.IsAlmostPrimitiveNative` | `Gametheory/Primitive.lean:22`, `Gametheory/Primitive.lean:201`, `Gametheory/Primitive.lean:216` |
| Room/primitive, door/almost-primitive, and full-color dictionary | `Primitive.isPrimitive_toPrimitiveSet_iff_room`, `Primitive.isAlmostPrimitive_iff_native`, `Primitive.almostPrimitive_subset_primitive_iff_doorof`, `Primitive.full_color_primitive_iff_colorful_associated_room` | `Gametheory/Primitive.lean:257`, `Gametheory/Primitive.lean:492`, `Gametheory/Primitive.lean:916`, `Gametheory/Primitive.lean:1082` |
| Primitive supersets and erase-insert replacement | `Primitive.native_almostPrimitive_incident_primitives_boundary_or_internal`, `Primitive.IsPrimitive.erase_replacement` | `Gametheory/Primitive.lean:891`, `Gametheory/Primitive.lean:656` |
| Replacement step to graph walk | `Primitive.SplitStep.edges`, `Primitive.SplitStep.walk` | `Gametheory/Primitive.lean:1345`, `Gametheory/Primitive.lean:1361` |
| Classical terminal trace | `Primitive.Trace`, `Primitive.Trace.nonempty` | `Gametheory/Primitive.lean:1415`, `Gametheory/Primitive.lean:1515` |
| Optional coordinate realization | `Primitive.Coordinate.exists_model`, `Primitive.Coordinate.IsPrimitive.erase_replacement` | `Gametheory/Primitive.lean:2175`, `Gametheory/Primitive.lean:2379` |
| Dominant-room grid estimates | `size_bound_in`, `size_bound_out` | `Gametheory/Brouwer.lean:210`, `Gametheory/Brouwer.lean:323` |
| Standard-simplex Brouwer theorem | `Brouwer` | `Gametheory/Brouwer.lean:737` |
| Flat/dependent index equivalence | `index_split`, `index_combine`, `index_split_combine_inverse`, `index_combine_split_inverse` | `Gametheory/Brouwer_product.lean:107`, `Gametheory/Brouwer_product.lean:118`, `Gametheory/Brouwer_product.lean:141`, `Gametheory/Brouwer_product.lean:206` |
| Adaptive repair | `deficit`, `tPush`, `pushTowardsZ`, `blockSum_pushTowardsZ_pos` | `Gametheory/Brouwer_product.lean:247`, `Gametheory/Brouwer_product.lean:251`, `Gametheory/Brouwer_product.lean:255`, `Gametheory/Brouwer_product.lean:540` |
| Product retraction | `project_embed_id`, `project_continuous`, `embed_continuous` | `Gametheory/Brouwer_product.lean:421`, `Gametheory/Brouwer_product.lean:610`, `Gametheory/Brouwer_product.lean:636` |
| Brouwer for dependent products | `Brouwer_Product` | `Gametheory/Brouwer_product.lean:664` |
| Finite player/strategy reindexing and fixed-point transport | `reindex`, `reindex_inv`, `reindex_right_inv`, `reindex_left_inv`, `map_simplex_equiv`, `Brouwer.mixedGame` | `Gametheory/Nash.lean:175`, `Gametheory/Nash.lean:178`, `Gametheory/Nash.lean:181`, `Gametheory/Nash.lean:198`, `Gametheory/Nash.lean:230`, `Gametheory/Nash.lean:264` |
| Expected payoff, mixed-equilibrium predicate, payoff linearity, and Nash-map continuity | `FinGame.mixed_g`, `FinGame.mixedNashEquilibrium`, `FinGame.mixed_g_linear`, `one_le_sum_g`, `nash_map_cont` | `Gametheory/Nash.lean:61`, `Gametheory/Nash.lean:161`, `Gametheory/Nash.lean:63`, `Gametheory/Nash.lean:386`, `Gametheory/Nash.lean:470` |
| Mixed Nash existence | `ExistsNashEq` | `Gametheory/Nash.lean:488` |
| Principal trust-boundary audit | `#print axioms` commands | `Gametheory/AxiomAudit.lean:16` |

## Module roles

The endpoint chain is:

```text
Scarf.lean <- ScarfPath.lean <- Brouwer.lean <- Brouwer_product.lean <- Nash.lean
```

`ScarfPath.lean`, `Primitive.lean`, and `PathComponents.lean` form the
structural branch.  They refine
the finite certificate with graph, primitive-set, replacement, and terminal
trace results. Although `Brouwer` imports `ScarfPath`, the path/trace
endpoints are not premises of its proof or the Nash proof.
`Gametheory/Examples/ScarfPrimitive.lean` supplies client examples checked
by the default build.

`GameTheory.lean` is the umbrella import.  `lakefile.lean` includes that root
module and all `Gametheory` submodules in the default library target, so the
single build command checks both the endpoint chain and the structural branch.

## Scope and trust

The trace theorem returns a classical `Nonempty` witness. The Brouwer
theorems are specialized to standard simplices and the
represented finite dependent products used by the game development.

`Primitive.Trace` stores a fully colored terminal set and an ordinary graph
walk from the boundary. It does not store a sequence of `SplitStep`
certificates, and its walk is not asserted to be free of backtracking.

The proof-bearing files contain no active `sorry` or `admit`, and declare no
custom `axiom`, `unsafe`, or `opaque` command.  The strings `sorry` that remain
in `Gametheory/Nash.lean` occur only inside commented-out experiments.
