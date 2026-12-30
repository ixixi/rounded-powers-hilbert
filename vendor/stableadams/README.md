# StableAdams results on complex points

This directory contains 62 modules from
[AxiomMath/StableAdams at 7c47f828](https://github.com/AxiomMath/StableAdams/tree/7c47f828a35db6ba4bb49c7835e50ae1480ba35c).
The [Apache License 2.0](LICENSE) and the notices in the source files are retained.
Each of the 28 modified files starts with a change notice.

## Results used

For a finite étale map to an affine complex scheme locally of finite type,
[finite_etale_isCoveringMap](StableAdams/Geometry/ComplexAnalytic/RiemannExistence/FullyFaithful/FiniteEtaleCoveringMap.lean)
gives a covering map on complex points with finite fibers. For two such maps,
[existsUnique_iso_of_homeomorph](StableAdams/Geometry/ComplexAnalytic/RiemannExistence/FullyFaithful/IsoOfHomeomorph.lean)
lifts a homeomorphism over the base to a unique isomorphism over that base.
For a finite type complex algebra,
[slc_AffPt](StableAdams/Geometry/RealAlgebraic/LocalContractibility/ComplexPoints.lean)
gives strong local contractibility of its complex points with the evaluation topology.

## Port to the project toolchain

Upstream uses Lean 4.37.0-rc1 and mathlib
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. This port uses Lean 4.35.0 and
mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` with `autoImplicit = false`.
Run `lake build StableAdams` from the project root to build these modules.

The excerpts retain the point functor, evaluation on points, the path-component
comparison, and local contractibility. We omitted unrelated simplicial and
cohomological constructions and their applications. This subset has no direct
or transitive import of TauCeti. We adjusted the imports for the older toolchain,
including removal of seven unavailable mathlib imports from `Tactic.Extensions`.
In `Delineable.lean` we made the equality of ring homomorphisms in
`eval_pC_conj` explicit using `RingHom.ext` and `Complex.conj_ofReal`.
