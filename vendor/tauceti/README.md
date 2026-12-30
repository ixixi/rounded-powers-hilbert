# Covering-space monodromy

[`TauCetiRPH/Monodromy.lean`](TauCetiRPH/Monodromy.lean) contains selected results
from [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti/tree/0b489ca4d4c3b3b23a5ae00c01836f9b31f255ba),
commit `0b489ca4d4c3b3b23a5ae00c01836f9b31f255ba`.
Copyright (c) 2026 The Tau Ceti contributors. The original [Apache 2.0 license](LICENSE) is included.

The selected declarations come from four files.

- [Groupoid equivalence](https://github.com/TauCetiProject/TauCeti/blob/0b489ca4d4c3b3b23a5ae00c01836f9b31f255ba/TauCeti/CategoryTheory/Groupoid/SingleObj.lean#L62-L133)
- [Restrictions to fibres](https://github.com/TauCetiProject/TauCeti/blob/0b489ca4d4c3b3b23a5ae00c01836f9b31f255ba/TauCeti/Logic/Function/Fiber.lean#L68-L103)
- [Monodromy and maps of coverings](https://github.com/TauCetiProject/TauCeti/blob/0b489ca4d4c3b3b23a5ae00c01836f9b31f255ba/TauCeti/Topology/Homotopy/Monodromy/Functoriality.lean)
- [Fullness over a locally path-connected base](https://github.com/TauCetiProject/TauCeti/blob/0b489ca4d4c3b3b23a5ae00c01836f9b31f255ba/TauCeti/Topology/Homotopy/Monodromy/Full.lean#L37-L205)

The original files target Lean 4.38.0-rc2. The extract uses a single module and
direct imports for Lean 4.35.0 and mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
The module headers, section boundaries and accompanying comments were adapted.
The proof bodies of the selected declarations are unchanged.
