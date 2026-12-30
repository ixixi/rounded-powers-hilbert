module

public import Mathlib.Algebra.MonoidAlgebra.Cardinal
public import RPH.Basic
public import Mathlib.LinearAlgebra.Countable
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.Cardinality

@[expose] public section


/-! A complex scalar fixed by all automorphisms over a number field
belongs to that field. We use countable subrings to handle both
algebraic and transcendental scalars. -/

noncomputable section
open scoped Classical
open Cardinal Polynomial IntermediateField
namespace RPH.Constants

theorem over_countable (R L M : Type) [CommRing R] [IsDomain R] [Countable R]
    [Field L] [Field M] [IsAlgClosed L] [IsAlgClosed M] [Algebra R L] [Algebra R M]
    [FaithfulSMul R L] [FaithfulSMul R M] (he : #L = #M) (hl : ℵ₀ < #L) :
    ∃ e : L ≃+* M, ∀ r : R, e (algebraMap R L r) = algebraMap R M r := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis R L
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis R M
  have h₁ := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ hs mk_le_aleph0 hl
  have h₂ := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ ht mk_le_aleph0 (hl.trans_eq he)
  obtain ⟨u⟩ := Cardinal.eq.mp (h₁.symm.trans (he.trans h₂))
  let A := Algebra.adjoin R (Set.range ((↑) : s → L))
  let B := Algebra.adjoin R (Set.range ((↑) : t → M))
  let e : A ≃ₐ[R] B := hs.1.aevalEquiv.symm.trans
    ((MvPolynomial.renameEquiv R u).trans ht.1.aevalEquiv)
  have : IsAlgClosure A L := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  have : IsAlgClosure B M := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  refine ⟨IsAlgClosure.equivOfEquiv L M e.toRingEquiv, fun r => ?_⟩
  rw [IsScalarTower.algebraMap_apply R A L, IsAlgClosure.equivOfEquiv_algebraMap,
    IsScalarTower.algebraMap_apply R B M]
  exact congrArg (algebraMap B M) (e.commutes r)

theorem extend_maps {R : Type} [CommRing R] [IsDomain R] [Countable R]
    (i j : R →+* ℂ) (hi : Function.Injective i) (hj : Function.Injective j) :
    ∃ σ : ℂ ≃+* ℂ, ∀ r, σ (i r) = j r := by
  have h : ℵ₀ < #ℂ := by rw [mk_complex]; exact aleph0_lt_continuum
  exact @over_countable R ℂ ℂ _ _ _ _ _ _ _ i.toAlgebra j.toAlgebra
    ((@faithfulSMul_iff_algebraMap_injective R ℂ _ _ i.toAlgebra).mpr hi)
    ((@faithfulSMul_iff_algebraMap_injective R ℂ _ _ j.toAlgebra).mpr hj) rfl h

variable {K : Type} [Field K] [NumberField K]

theorem move_transcendental [Algebra K ℂ] {x : ℂ} (hx : Transcendental K x) :
    ∃ σ : ℂ ≃+* ℂ, (∀ c, σ (algebraMap K ℂ c) = algebraMap K ℂ c) ∧ σ x ≠ x := by
  have hy : Transcendental K (x + 1) := by
    intro h
    exact hx (by simpa using h.sub (isAlgebraic_one (R := K) (A := ℂ)))
  have : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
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
  have : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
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


/-- A vector with minimal support outside the exceptional subspace can be
scaled so that all of its coordinates descend to the coefficient field. -/
theorem descend_vector (ι : K →+* ℂ) {V I : Type} [AddCommGroup V] [Module ℂ V]
    (c : V →ₗ[ℂ] (I → ℂ)) (s : V → Finset I) (hs : ∀ v i, i ∈ s v ↔ c v i ≠ 0)
    (hzero : ∀ v, s v = ∅ → v = 0)
    (U W : Submodule ℂ V)
    (hact : ∀ v ∈ U, ∀ σ : ℂ ≃+* ℂ, (∀ a, σ (ι a) = ι a) →
      ∃ w ∈ U, ∀ i, c w i = σ (c v i))
    (hex : ∃ v ∈ U, v ∉ W) :
    ∃ v ∈ U, v ∉ W ∧ ∀ i, c v i ∈ ι.range := by
  have hex' : ∃ n : ℕ, ∃ v ∈ U, v ∉ W ∧ (s v).card = n := by
    obtain ⟨v,hv,hw⟩ := hex
    exact ⟨_,v,hv,hw,rfl⟩
  obtain ⟨p,hp,hpw,hcard⟩ := Nat.find_spec hex'
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr
    (show s p ≠ ∅ from fun h => hpw ((hzero p h).symm ▸ W.zero_mem))
  have hc := (hs p i).mp hi
  let v := (c p i)⁻¹ • p
  have hv : v ∈ U := U.smul_mem _ hp
  have hvw : v ∉ W := fun h => hpw (by simpa [v, smul_smul, hc] using W.smul_mem (c p i) h)
  have hvs : s v = s p := by ext j; simp [hs,v,hc]
  have hvi : c v i = 1 := by simp [v,hc]
  have hmin (q : V) (hqu : q ∈ U) (hq : s q ⊂ s v) : q ∈ W := by
    by_contra hw
    have hh := Nat.find_min' hex' (show ∃ r ∈ U, r ∉ W ∧ (s r).card = (s q).card from
      ⟨q,hqu,hw,rfl⟩)
    rw [← hcard, ← hvs] at hh
    exact not_lt.mpr hh (Finset.card_lt_card hq)
  refine ⟨v,hv,hvw,?_⟩
  intro j
  apply fixed ι
  intro σ hσ
  obtain ⟨w,hw,he⟩ := hact v hv σ hσ
  let q := v - w
  have hqu : q ∈ U := U.sub_mem hv hw
  have hqs : s q ⊆ s v := by
    intro l hl
    rw [hs] at hl ⊢
    exact fun h => hl (by simp [q,he,h])
  have hqw : q ∈ W := hmin q hqu ⟨hqs, fun h => (hs q i).mp
    (h ((hs v i).mpr (hvi ▸ one_ne_zero))) (by simp [q,he,hvi])⟩
  by_contra hne
  have hj : c q j ≠ 0 := by simpa [q, he, sub_eq_zero] using Ne.symm hne
  let a := c v j / c q j
  have hr : v - a • q ∈ W := by
    apply hmin _ (U.sub_mem hv (U.smul_mem a hqu))
    constructor
    · intro l hl
      rw [hs] at hl ⊢
      intro h
      have h' : c q l = 0 := by
        by_contra h'
        exact (hs v l).mp (hqs ((hs q l).mpr h')) h
      exact hl (by simp [h,h'])
    · intro h
      exact (hs _ j).mp (h (hqs ((hs q j).mpr hj))) (by simp [a,div_mul_cancel₀ _ hj])
  exact hvw (by simpa using W.add_mem hr (W.smul_mem a hqw))

end RPH.Constants
