module

public import RPH.LiftCriterion
public import RPH.PureIndex
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.RamificationInertia.Ramification

@[expose] public section


/-! Application of purity of the branch locus to the normalized Laurent cover.
The external input is local, contains no Laurent ring or normalization,
and has no conclusion at a point of local dimension zero. -/
noncomputable section
open scoped nonZeroDivisors
open RPH.Laurent
namespace RPH.Series

/-- The affine finite-type case of Stacks, Tag 0BMB (Lemma 58.21.4).
The local ring at the source is a normal domain, and generalizations
of the point are the primes contained in its prime ideal. -/
def BranchPurity : Prop :=
  ∀ (R D : Type) [CommRing R] [CommRing D] [IsNoetherianRing R] [IsNoetherianRing D]
    [Algebra R D] [Algebra.FiniteType R D] (q : Ideal D) [q.IsPrime],
    IsDomain (Localization.AtPrime q) →
    IsIntegrallyClosed (Localization.AtPrime q) →
    IsRegularLocalRing (Localization.AtPrime (q.under R)) →
    Algebra.QuasiFiniteAt R q →
    ringKrullDim (Localization.AtPrime q) = ringKrullDim (Localization.AtPrime (q.under R)) →
    1 ≤ ringKrullDim (Localization.AtPrime q) →
    (∀ (p : Ideal D) [p.IsPrime], p ≤ q → ringKrullDim (Localization.AtPrime p) = 1 →
      Algebra.IsUnramifiedAt R p) → Algebra.IsEtaleAt R q

/-- Regularity follows from the polynomial presentation after localizing
again at the prime in question. -/
theorem regular_laurent (E : Type) [Field E] (s l : ℕ) :
    IsRegularRing (RingOf E s l) := by
  let _ := (LaurentNormal.embed E s l).toAlgebra
  have := LaurentNormal.localization E s l
  have := Power.noetherian E s l
  refine isRegularRing_iff.mpr fun q _ => ?_
  let p := q.comap (algebraMap (LaurentNormal.Pol E s l) (RingOf E s l))
  have : IsLocalization.AtPrime (Localization.AtPrime q) p :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (LaurentNormal.inverted E s l) _ q
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) (Localization.AtPrime q)).toRingEquiv

section Local
variable {R D : Type} [CommRing R] [CommRing D] [IsDomain R] [IsDomain D]
    [IsNoetherianRing D] [Algebra R D] [FaithfulSMul R D]
    [Module.Finite R D] [IsIntegrallyClosed R]

/-- The dimension formula has zero correction term by incomparability. -/
theorem local_dimensions (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [Algebra R D] [FaithfulSMul R D] [Module.Finite R D] [IsIntegrallyClosed R]
    (q : Ideal D) [q.IsPrime] :
    ringKrullDim (Localization.AtPrime q) = ringKrullDim (Localization.AtPrime (q.under R)) := by
  have h := Ideal.IsIntegral.mem_minimalPrimes_map_under (R := R) q
  rw [Ideal.minimalPrimes_eq_comap] at h
  obtain ⟨p,hp,he⟩ := h
  have : p.IsPrime := hp.1.1
  have hp0 := Ideal.height_eq_zero_iff.mpr hp
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height q,
    IsLocalization.AtPrime.ringKrullDim_eq_height (q.under R),
    Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (q.under R) q]
  have he' := congrArg (Ideal.map (Ideal.Quotient.mk ((q.under R).map (algebraMap R D)))) he
  rw [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at he'
  rw [← he', hp0, add_zero]

variable [IsIntegrallyClosed D] [IsRegularRing R]

/-- Discharge the local hypotheses of purity away from the generic point. -/
theorem etale_at_positive (h : BranchPurity) (q : Ideal D) [q.IsPrime]
    (hq : 1 ≤ q.height)
    (hu : ∀ (p : Ideal D) [p.IsPrime], p ≤ q → p.height = 1 → Algebra.IsUnramifiedAt R p) :
    Algebra.IsEtaleAt R q := by
  refine h R D q inferInstance ?_ inferInstance inferInstance (local_dimensions R q) ?_ ?_
  · exact isIntegrallyClosed_of_isLocalization _ q.primeCompl q.primeCompl_le_nonZeroDivisors
  · simpa [IsLocalization.AtPrime.ringKrullDim_eq_height q] using hq
  · intro p hp hle hdim
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p] at hdim
    exact hu p hle (by simpa using hdim)

end Local

variable {E : Type} [Field E] [CharZero E] {s l : ℕ}
local notation "A₀" => RingOf E s l
local notation "L₀" => TorusField E s l
variable (Ω : Type) [Field Ω] [Algebra (RingOf E s l) Ω] [Algebra (TorusField E s l) Ω]
  [IsScalarTower (RingOf E s l) (TorusField E s l) Ω] [FiniteDimensional (TorusField E s l) Ω]
local notation "D₀" => integralClosure (RingOf E s l) Ω

omit [CharZero E] [FiniteDimensional L₀ Ω] in
theorem faithful_normalization : FaithfulSMul A₀ D₀ := by
  have hi : Function.Injective (algebraMap A₀ Ω) := by
    rw [IsScalarTower.algebraMap_eq A₀ L₀ Ω]
    exact (algebraMap L₀ Ω).injective.comp (IsFractionRing.injective A₀ L₀)
  apply (faithfulSMul_iff_algebraMap_injective _ _).mpr
  intro x y he
  apply hi
  rw [IsScalarTower.algebraMap_apply A₀ D₀ Ω, IsScalarTower.algebraMap_apply A₀ D₀ Ω y, he]

/-- The generic point is separable even if the Laurent ring itself is a field. -/
theorem etale_generic : Algebra.IsEtaleAt A₀ (⊥ : Ideal D₀) := by
  have := (LaurentNormal.closure_normal (E := E) (s := s) (l := l) Ω).2.2
  have : CharZero A₀ := charZero_of_injective_ringHom (algebraMap E A₀).injective
  have : CharZero L₀ := charZero_of_injective_ringHom (IsFractionRing.injective A₀ L₀)
  have : Algebra.FormallyEtale A₀ L₀ := .of_isLocalization A₀⁰
  have : Algebra.FormallyEtale L₀ Ω := .of_isSeparable L₀ Ω
  have := Algebra.FormallyEtale.comp A₀ L₀ Ω
  have : IsLocalization (⊥ : Ideal D₀).primeCompl Ω := by
    rw [Ideal.primeCompl_bot]
    infer_instance
  exact Algebra.FormallyEtale.of_equiv
    ((IsLocalization.algEquiv (⊥ : Ideal D₀).primeCompl Ω
      (Localization.AtPrime (⊥ : Ideal D₀))).restrictScalars A₀)

omit [Algebra L₀ Ω] [IsScalarTower A₀ L₀ Ω] [FiniteDimensional L₀ Ω] in
/-- Residue extensions are separable at every prime over a characteristic-zero field. -/
theorem residue_separable (p : Ideal A₀) [p.IsPrime] :
    Algebra.HasSeparableResidueFieldsAt A₀ D₀ p := by
  have : CharZero p.ResidueField := charZero_of_injective_ringHom
    (((algebraMap A₀ p.ResidueField).comp (algebraMap E A₀)).injective)
  infer_instance

set_option maxHeartbeats 800000 in
theorem index_gt_one (h : BranchPurity) (q : Ideal D₀) [q.IsPrime] (hq : q.height = 1)
    (hb : ¬ Algebra.IsEtaleAt A₀ q) : 1 < q.ramificationIdx A₀ := by
  have := regular_laurent E s l
  have := LaurentNormal.normal E s l
  have := LaurentNormal.finite_closure (E := E) (s := s) (l := l) Ω
  have := faithful_normalization (E := E) (s := s) (l := l) Ω
  obtain ⟨hn,hi,_⟩ := LaurentNormal.closure_normal (E := E) (s := s) (l := l) Ω
  have := residue_separable Ω (q.under A₀)
  have hpos := Ideal.ramificationIdx_pos A₀ q
  suffices q.ramificationIdx A₀ ≠ 1 by omega
  intro h1
  apply hb
  refine etale_at_positive h q hq.ge ?_
  intro p hp hle hp1
  have he : p = q := by
    by_contra hne
    have hlt := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hle hne)
    rw [hp1,hq] at hlt
    norm_num at hlt
  subst p
  exact Ideal.ramificationIdx_eq_one_iff.mp h1

set_option maxHeartbeats 800000 in
theorem etale_of_indices (h : BranchPurity)
    (he : ∀ (q : Ideal D₀) [q.IsPrime], q.height = 1 → q.ramificationIdx A₀ = 1) :
    Algebra.Etale A₀ D₀ := by
  have := regular_laurent E s l
  have := LaurentNormal.normal E s l
  have := LaurentNormal.finite_closure (E := E) (s := s) (l := l) Ω
  have := faithful_normalization (E := E) (s := s) (l := l) Ω
  obtain ⟨hn,hi,_⟩ := LaurentNormal.closure_normal (E := E) (s := s) (l := l) Ω
  have : Algebra.FinitePresentation A₀ D₀ := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  apply Algebra.etaleLocus_eq_univ_iff_etale.mp
  apply Set.eq_univ_of_forall
  rintro ⟨q,hq⟩
  change Algebra.IsEtaleAt A₀ q
  by_cases hx : q = ⊥
  · subst q
    exact etale_generic Ω
  refine etale_at_positive h q (by simpa [Order.one_le_iff_ne_zero] using hx) ?_
  intro p hp _ h1
  have := residue_separable Ω (p.under A₀)
  exact Ideal.ramificationIdx_eq_one_iff.mp (he p h1)

/-- The precise purity input consumed by the lift criterion. -/
theorem purity_of_branch (h : BranchPurity) (s : ℕ) : Purity s := by
  intro l E _ _ Ω _ _ _ _ _ hq
  have := LaurentNormal.finite_closure (E := E) (s := s) (l := l) Ω
  refine etale_of_indices (E := E) (s := s) (l := l) Ω h ?_
  intro q hp h1
  have := hq q h1
  exact Ideal.ramificationIdx_eq_one q (RingOf E s l)

/-- Given the pole chosen in the branch criterion, the exponent used in
the Laurent argument is the local ramification index, strictly larger
than one at a non-étale divisor. -/
theorem ramified_order (h : BranchPurity) (q : Ideal D₀) [q.IsPrime] (hq : q.height = 1)
    (hb : ¬ Algebra.IsEtaleAt A₀ q) {v : AddValuation Ω (WithTop ℤ)}
    (hv : DivisorOrder.HasCenter q v) {ξ : Ω} (hξ : v ξ = (↑(-1 : ℤ) : WithTop ℤ)) :
    ∃ F : A₀, Prime F ∧ q.under A₀ = Ideal.span {F} ∧ 1 < q.ramificationIdx A₀ ∧
      v (algebraMap A₀ Ω F) = ((q.ramificationIdx A₀ : ℤ) : WithTop ℤ) := by
  have := regular_laurent E s l
  have := LaurentNormal.factorial E s l
  have := LaurentNormal.finite_closure (E := E) (s := s) (l := l) Ω
  have := faithful_normalization (E := E) (s := s) (l := l) Ω
  obtain ⟨hn,hi,hf⟩ := LaurentNormal.closure_normal (E := E) (s := s) (l := l) Ω
  obtain ⟨F,hF,hc⟩ := PrimePower.contraction (R := A₀) q hq
  refine ⟨F,hF,hc,index_gt_one Ω h q hq hb,order_eq_index hq hc ?_ hv hξ⟩
  have hi' : Function.Injective (algebraMap A₀ Ω) := by
    rw [IsScalarTower.algebraMap_eq A₀ L₀ Ω]
    exact (algebraMap L₀ Ω).injective.comp (IsFractionRing.injective A₀ L₀)
  exact (map_ne_zero_iff _ hi').mpr hF.ne_zero

end RPH.Series
