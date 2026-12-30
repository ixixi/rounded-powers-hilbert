module

public import RPH.Classification
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section


/-! A common square cannot satisfy the geometric test in dimension at least
the rank. Sign change fixes the pulled-back field but moves a free variable. -/
noncomputable section
namespace RPH
variable {s d k : ℕ}

def negativePolynomial (s : ℕ) : Params s ℂ ≃ₐ[ℂ] Params s ℂ := by
  let v : Params s ℂ →ₐ[ℂ] Params s ℂ :=
    MvPolynomial.aeval fun j => -MvPolynomial.X j
  have h : v.comp v = AlgHom.id ℂ _ := by
    ext j
    simp [v]
  exact AlgEquiv.ofAlgHom v v h h

def negative (s : ℕ) : Functions s ℂ ≃ₐ[ℂ] Functions s ℂ :=
  IsFractionRing.algEquivOfAlgEquiv (negativePolynomial s)

theorem negative_variable (j : Fin s) :
    negative s (algebraMap (Params s ℂ) (Functions s ℂ) (MvPolynomial.X j)) =
     -algebraMap (Params s ℂ) (Functions s ℂ) (MvPolynomial.X j) := by
  rw [negative, IsFractionRing.algEquivOfAlgEquiv_algebraMap, ← map_neg]
  congr 1
  exact MvPolynomial.aeval_X _ j

theorem trdeg_functions (s : ℕ) : Algebra.trdeg ℂ (Functions s ℂ) = s := by
  let : Algebra.IsAlgebraic (Params s ℂ) (Functions s ℂ) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (Params s ℂ))
  have h := (IsTranscendenceBasis.mvPolynomial (Fin s) ℂ).algebraMap_comp
    (A := Functions s ℂ)
  rw [← h.cardinalMk_eq_trdeg, Cardinal.mk_fin]

theorem invariant_obstruction (Y : Fin d → Functions s ℂ) (hs : 0 < s) (hr : s ≤ d)
    (hfix : ∀ i, negative s (Y i) = Y i) : ¬RegularMap Y := by
  rintro ⟨hind,hclosed⟩
  have h : Algebra.trdeg ℂ (Functions s ℂ) ≤ Cardinal.mk (Fin d) := by
    rw [trdeg_functions, Cardinal.mk_fin]
    exact_mod_cast hr
  have halg := (hind.isTranscendenceBasis_of_trdeg_le_of_finite h).isAlgebraic_field
  let j : Fin s := ⟨0,hs⟩
  let X := algebraMap (Params s ℂ) (Functions s ℂ) (MvPolynomial.X j)
  have hm : X ∈ IntermediateField.adjoin ℂ (Set.range Y) :=
    hclosed X (Algebra.IsAlgebraic.isAlgebraic X)
  have hX : negative s X = X := by
    apply (IntermediateField.forall_mem_adjoin_smul_eq_self_iff ℂ (negative s)
      (S := Set.range Y)).mpr _ X hm
    rintro _ ⟨i,rfl⟩
    exact hfix i
  rw [show negative s X = -X from negative_variable j, neg_eq_self] at hX
  exact MvPolynomial.X_ne_zero j (IsFractionRing.to_map_eq_zero_iff.mp hX)

namespace Frame
variable {K : Type} [Field K] [NumberField K] {a : Fin k → ℝ}
    (f : Frame a K)

theorem square_failure (π : (Fin k → K) →ₗ[K] (Fin d → K)) (c : ℕ)
    (hs : 0 < f.s) (hr : f.s ≤ d) : ¬RegularMap (f.pullback π c 2) := by
  apply invariant_obstruction _ hs hr
  intro i
  simp only [pullback, map_sum, map_mul, AlgEquiv.commutes, map_prod,
    map_zpow₀, map_pow, negative_variable, neg_sq]

theorem rank_pos (hk : 0 < k) (ha : ∀ i, 1 < a i) : 0 < f.s := by
  have hj := ha ⟨0,hk⟩
  obtain ⟨u,_,hu⟩ := f.covers (AlgEquiv.refl) ⟨0,hk⟩
  by_contra! hs
  have hu0 : Multiplicative.ofAdd u = 1 := by
    apply Multiplicative.toAdd.injective
    funext j
    exact (Nat.not_lt_of_ge hs (Nat.zero_lt_of_lt j.isLt)).elim
  change (f.g (Multiplicative.ofAdd u) : K) = f.b ⟨0,hk⟩ ^ f.M at hu
  have h := congrArg f.incl hu
  simp only [hu0, map_one, Units.val_one, map_pow, f.lift] at h
  exact (one_lt_pow₀ hj f.pos.ne').ne (by exact_mod_cast h)

theorem above (hk : 0 < k) (ha : ∀ i, 1 < a i) (hW : f.W 0 = ⊥)
    (hr : f.s ≤ k) : ¬ f.Good := by
  intro hg
  have hrat : RationalProjection (LinearMap.id : (Fin k → K) →ₗ[K] (Fin k → K)) := by
    intro i j
    by_cases h : j = i
    · exact ⟨1,by simp [h]⟩
    · exact ⟨0,by simp [h]⟩
  apply f.square_failure LinearMap.id 0 (f.rank_pos hk ha) hr
  exact hg 0 f.pos k LinearMap.id (fun x => ⟨x,rfl⟩) hrat
    (by rw [LinearMap.ker_id, hW]) 2 (by decide)
end Frame
end RPH
