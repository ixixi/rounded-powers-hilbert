# Fixed-form Subspace Theorem

The Lean sources in this directory come from [Ralf Stephan's Subspace-Theorems](https://github.com/rwst/Subspace-Theorems/tree/e345643c2531c6902c38d316c3490f5b55b182cc), commit `e345643c2531c6902c38d316c3490f5b55b182cc`, under the [Apache License 2.0](LICENSE). The 127 modules form the transitive import closure of `DiophantineApproximation.SubspaceTheorem` outside mathlib.

The following changes allow compilation with Lean 4.35.0 and mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

- `ArithmeticHeights/GramCovolume.lean` imports `Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace`.
- `ArithmeticHeights/SUnitTheorem.lean` imports `Mathlib.LinearAlgebra.Dimension.Torsion.Basic`.
- `ArithmeticHeights/PrekopaLeindler.lean` appends `_realWeights` to the name of the real-weight version of `ENNReal.geom_mean_le_arith_mean2_weighted` and its use.
- `DiophantineApproximation/ModuleCovolume.lean` replaces one recursive simplification by explicit rewriting with `FractionalIdeal.coeIdeal_bot` and `mul_zero`.

The theorem used by the project is `NumberField.exists_finset_submodule_of_approxProd_le`. Its statement and proof are unchanged.
