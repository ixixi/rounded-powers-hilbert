# Purity of the branch locus

The 106 Lean source files under `Pcf/` form the local import closure of
[`Pcf.Stacks.Purity.Tag0BMA`](https://github.com/tdupu/pcfawd-formalization/blob/92d22a96518a840f6ea3323f407c86798c40e101/library/Pcf/Stacks/Purity/Tag0BMA.lean)
in the [PCF formalization](https://github.com/tdupu/pcfawd-formalization/tree/92d22a96518a840f6ea3323f407c86798c40e101/library).
They are copied unchanged from `library/Pcf/` at commit
`92d22a96518a840f6ea3323f407c86798c40e101`.
The upstream project pins Lean 4.35.0 and mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`.

The theorem `Pcf.Stacks.zariskiNagataPurity` proves the affine, pointwise
form of [Stacks Tag 0BMB](https://stacks.math.columbia.edu/tag/0BMB).
The application to `RPH.Series.BranchPurity` is in `RPHInputs.Purity`.
The proof uses the torsion-free form of the intermediate result for a
punctured spectrum. The PCF proof establishes that hypothesis internally.

The original [Apache 2.0 license](LICENSE), copyright notices, authors
and attribution comments are retained. The closure includes PCF's versions
of files from [mathlib PR 29802](https://github.com/leanprover-community/mathlib4/pull/29802)
under `Pcf/Vendor/RegularLocalization/`, and the attribution to
[RegularLocalRings](https://github.com/JarodAlper/RegularLocalRings) in
`Pcf/Bounding/RegularLocalDomain.lean`.
