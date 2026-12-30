# Vojta's truncated height inequality and the accompanying setup

This directory contains the import closure of
[OAI.NumberTheory.Vojta.Main](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Vojta/Main.lean)
in OpenAI's [Lean sources](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean),
revision `d8a83e95f2784780115951f4e26343f0de305676`. The 1,266 Lean modules include the
unmodified statements and the proofs of `geometric_and_arithmetic_setup` and
`truncated_height_inequality`. The [Apache License 2.0](LICENSE) is copied
from the same revision's Lean directory.

The upstream toolchain is Lean 4.34.1 with mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`. RPH builds these modules
with Lean 4.35.0 and mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
Of the 1,266 files, 1,231 are byte-identical to the originals.
The other 35 have a notice at the top identifying compatibility changes.
These cover import paths and visibility, explicit type class instances,
renamed lemmas and changes to argument lists and data representations.
To keep both copies of two lemmas with different statements or argument
orders available alongside the subspace theorem library, the OAI versions
are called `MvPolynomial.coeff_add_apply_oai` and
`MvPolynomial.card_support_le_oai`. Their statements and proofs are
unchanged.
To compare a file with the upstream version, use its relative path under
`lean/` in the revision above. The modules share one copy of
`OAI.NumberTheory.Vojta.Statements` with RPH. The comparison challenge
files are excluded.

The import closure also includes
[`OAI.NumberTheory.Transcendence.Geo.Smooth.PD`](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Transcendence/Geo/Smooth/PD.lean).
RPH uses its theorem `IsRegularLocalRing.uniqueFactorizationMonoid`
for factoriality of regular local rings. Its only change here is an extra
public import of `Mathlib.Algebra.Category.ModuleCat.Projective` and the
file notice.

Run the following command from the project root.

```sh
lake build OAI.NumberTheory.Vojta.Main OAI.NumberTheory.Transcendence.Geo.Smooth.PD
```

See the [project README](../../README.md) for the checks on these applications.
