module

public import RPH.ConstantMove

@[expose] public section


/-! The countable constant field can include independent affine variables.
The scalar argument of ConstantMove only needs characteristic zero. -/
noncomputable section
open Polynomial IntermediateField
open RPH.Constants (extend_maps)
namespace RPH.CountableConstants

variable {K : Type} [Field K] [Countable K] [CharZero K]

omit [CharZero K] in
theorem move_transcendental [Algebra K ℂ] {x : ℂ} (hx : Transcendental K x) :
    ∃ σ : ℂ ≃+* ℂ, (∀ c, σ (algebraMap K ℂ c) = algebraMap K ℂ c) ∧ σ x ≠ x := by
  have hy : Transcendental K (x + 1) := by
    intro h
    exact hx (by simpa using h.sub (isAlgebraic_one (R := K) (A := ℂ)))
  have : Countable K[X] := Polynomial.toFinsupp_injective.countable
  obtain ⟨σ, hσ⟩ := extend_maps (aeval x : K[X] →ₐ[K] ℂ).toRingHom
    (aeval (x+1) : K[X] →ₐ[K] ℂ).toRingHom
    (transcendental_iff_injective.mp hx) (transcendental_iff_injective.mp hy)
  change ∀ p : K[X], σ (aeval x p) = aeval (x+1) p at hσ
  refine ⟨σ, fun c => by simpa using hσ (C c), ?_⟩
  have h : σ x = x+1 := by simpa using hσ X
  simp [h]

theorem move_algebraic [Algebra K ℂ] {x : ℂ} (hx : IsAlgebraic K x)
    (hn : x ∉ (algebraMap K ℂ).range) :
    ∃ σ : ℂ ≃+* ℂ, (∀ c, σ (algebraMap K ℂ c) = algebraMap K ℂ c) ∧ σ x ≠ x := by
  have hsep : IsSeparable K x := (minpoly.irreducible hx.isIntegral).separable
  obtain ⟨y, hne, hy⟩ := (notMem_iff_exists_ne_and_isConjRoot hsep
    (IsAlgClosed.splits _)).mp hn
  have hroot : y ∈ (minpoly K x).aroots ℂ :=
    mem_aroots.mpr ⟨minpoly.ne_zero hx.isIntegral, by rw [hy, minpoly.aeval]⟩
  let j : K⟮x⟯ →ₐ[K] ℂ := (algHomAdjoinIntegralEquiv K hx.isIntegral).symm ⟨y,hroot⟩
  have hj : j (AdjoinSimple.gen K x) = y := algHomAdjoinIntegralEquiv_symm_apply_gen _ _ _
  have : FiniteDimensional K K⟮x⟯ := adjoin.finiteDimensional hx.isIntegral
  have : Countable K⟮x⟯ := Finsupp.Countable.of_moduleFinite (R := K)
  obtain ⟨σ, hσ⟩ := extend_maps (algebraMap K⟮x⟯ ℂ) j.toRingHom
    (algebraMap K⟮x⟯ ℂ).injective j.injective
  have he (a : K⟮x⟯) : σ a.val = j a := hσ a
  refine ⟨σ, fun c => (he (algebraMap K _ c)).trans (j.commutes c), ?_⟩
  exact fun h => hne (h.symm.trans ((he (AdjoinSimple.gen K x)).trans hj))

theorem fixed (ι : K →+* ℂ) {x : ℂ}
    (hx : ∀ σ : ℂ ≃+* ℂ, (∀ c, σ (ι c) = ι c) → σ x = x) : x ∈ ι.range := by
  let : Algebra K ℂ := ι.toAlgebra
  by_contra h
  by_cases h' : IsAlgebraic K x
  · obtain ⟨σ,hσ,hn⟩ := move_algebraic h' h
    exact hn (hx σ hσ)
  · obtain ⟨σ,hσ,hn⟩ := move_transcendental (K := K) (x := x) h'
    exact hn (hx σ hσ)


end RPH.CountableConstants
