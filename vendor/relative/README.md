# Complex points of products and relative tensor products

These excerpts provide the two point decompositions used by `RPHInputs.CFibres`.
The target is Lean 4.35.0 with mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`.

## Finite products

`RPHRelative/Pi.lean` comes from AxiomMath's [StableAdams, PiAlgebra.lean](https://github.com/AxiomMath/StableAdams/blob/7c47f828a35db6ba4bb49c7835e50ae1480ba35c/StableAdams/AlgebraicGeometry/Analytification/ComplexPoints/PiAlgebra.lean#L27-L114)
at `7c47f828a35db6ba4bb49c7835e50ae1480ba35c` (Lean 4.37.0-rc1).
It retains lines 27–39 and 64–114 with their original declarations and proofs.
It imports the port of `EvaluationTopology` directly.
See [LICENSE-StableAdams](LICENSE-StableAdams) for the Apache 2.0 license.

## Compatible pairs

`RPHRelative/Tensor.lean` comes from the Tau Ceti contributors'
[TauCeti](https://github.com/TauCetiProject/TauCeti/tree/0b489ca4d4c3b3b23a5ae00c01836f9b31f255ba)
at `0b489ca4d4c3b3b23a5ae00c01836f9b31f255ba` (Lean 4.38.0-rc2).
It retains the ring lifts from
[Maps.lean](https://github.com/TauCetiProject/TauCeti/blob/0b489ca4d4c3b3b23a5ae00c01836f9b31f255ba/TauCeti/RingTheory/TensorProduct/Maps.lean#L422-L504)
(lines 422–458, 471–491 and 504), followed by
[Compatible.lean](https://github.com/TauCetiProject/TauCeti/blob/0b489ca4d4c3b3b23a5ae00c01836f9b31f255ba/TauCeti/RingTheory/TensorProduct/Compatible.lean#L26-L121)
(lines 26–121). The import is reduced to mathlib's tensor product maps.
The proof of `AlgHom.tensorProductLift_tmul` spells out the compatibility
argument `congrArg AlgHom.toRingHom h` to guide elaboration.
See [LICENSE](LICENSE) for the Apache 2.0 license.

The equivalence `TauCeti.relativeTensorProductEquiv` is the underlying
equivalence of the
[relative tensor product homeomorphism](https://github.com/TauCetiProject/TauCeti/blob/0b489ca4d4c3b3b23a5ae00c01836f9b31f255ba/TauCeti/Topology/Algebra/PointTopology/FiberProduct.lean#L46-L57).
The right restriction is continuous by `AffPt.continuous_comap` for
the evaluation topology used throughout the comparison.
