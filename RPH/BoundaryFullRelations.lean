module

public import RPH.ConstantEquations
public import RPH.RegularConstants

@[expose] public section


/-! Descent of equations with a bound on the degree in the algebraic
variable. This bound lets us compare degrees before and after the change
of constants to the complex numbers. -/
noncomputable section
open scoped Classical nonZeroDivisors
open Polynomial IntermediateField RPH.Constants
namespace RPH.BoundaryFull
variable {d s : ℕ} {K : Type} [Field K]

def bounded (d n : ℕ) : Submodule ℂ (Family d ℂ) where
  carrier := {F | F.natDegree ≤ n}
  zero_mem' := by simp
  add_mem' hp hq := natDegree_add_le _ _ |>.trans (max_le hp hq)
  smul_mem' c p hp := (natDegree_smul_le c p).trans hp

theorem descend_degree [NumberField K] (ι : K →+* ℂ) (Y : Fin d → Functions s K)
    (x : Functions s K) (F : Family d ℂ) (hF : F ≠ 0)
    (he : F.eval₂ (MvPolynomial.aeval (fun i => changeField s ι (Y i))).toRingHom
        (changeField s ι x) = 0) :
    ∃ P : Family d K, P ≠ 0 ∧ P.natDegree ≤ F.natDegree ∧
      P.eval₂ (MvPolynomial.aeval Y).toRingHom x = 0 := by
  let Z := fun i => changeField s ι (Y i)
  let U := equations Z (changeField s ι x) ⊓ bounded d F.natDegree
  have hU : ∃ P ∈ U, P ∉ (⊥ : Submodule ℂ (Family d ℂ)) := ⟨F,⟨he,le_refl F.natDegree⟩,by simpa using hF⟩
  have hact (P : Family d ℂ) (hp : P ∈ U) (σ : ℂ ≃+* ℂ) (hσ : ∀ a, σ (ι a) = ι a) :
      ∃ Q ∈ U, ∀ i, coordinateMap d Q i = σ (coordinateMap d P i) := by
    refine ⟨P.map (MvPolynomial.map σ.toRingHom), ⟨?_,natDegree_map_le.trans hp.2⟩, fun i => ?_⟩
    · have hp' : P.eval₂ (MvPolynomial.aeval Z).toRingHom (changeField s ι x) = 0 := hp.1
      have ht := transfer_equation σ.toRingHom Z (changeField s ι x) P
      rw [hp',map_zero,stable_after_change hσ,
        show (fun i => changeField s σ.toRingHom (Z i)) = Z from
          funext fun i => stable_after_change hσ (Y i)] at ht
      exact ht
    · simp [coordinateMap,coeff_map,MvPolynomial.coeff_map]
  obtain ⟨G,hG,hne,hc⟩ := descend_vector ι (coordinateMap d) coeffIndex
    index_mem index_empty U ⊥ hact hU
  have hl : G ∈ Polynomial.lifts (MvPolynomial.map ι) :=
    (lifts_iff_coeff_lifts G).mpr fun n => unmap ι (G.coeff n) fun m => hc ⟨n,m⟩
  obtain ⟨P,rfl⟩ := hl
  refine ⟨P,fun h => hne (by simp [h]),?_,?_⟩
  · have h : (P.map (MvPolynomial.map ι)).natDegree ≤ F.natDegree := hG.2
    rwa [natDegree_map_eq_of_injective (MvPolynomial.map_injective _ ι.injective)] at h
  · apply (changeField s ι).injective
    rw [map_zero,← transfer_equation]
    exact hG.1

theorem minimal_degree {Y : Fin d → Functions s K} (hi : AlgebraicIndependent K Y)
    (x : Functions s K) (P : Family d K) (hp : P ≠ 0)
    (he : P.eval₂ (MvPolynomial.aeval Y).toRingHom x = 0) :
    (minpoly (adjoin K (Set.range Y)) x).natDegree ≤ P.natDegree := by
  let T := adjoin K (Set.range Y)
  let g : Params d K →+* T :=
    hi.aevalEquivField.toRingEquiv.toRingHom.comp (algebraMap (Params d K) (Functions d K))
  have hg : Function.Injective g :=
    hi.aevalEquivField.injective.comp (IsFractionRing.injective _ _)
  have hz : aeval x (P.map g) = 0 := by
    rw [aeval_def,eval₂_map,show (algebraMap T (Functions s K)).comp g =
        (MvPolynomial.aeval Y).toRingHom from RingHom.ext fun p =>
        hi.aevalEquivField_algebraMap_apply_coe p]
    exact he
  exact (natDegree_le_of_dvd (minpoly.dvd T x hz)
    ((Polynomial.map_ne_zero_iff hg).mpr hp)).trans natDegree_map_le

/-- Clear coefficient denominators without changing the degree in the
last variable. -/
theorem minimal_equation {Y : Fin d → Functions s K} (hi : AlgebraicIndependent K Y)
    {x : Functions s K} (hx : IsIntegral (adjoin K (Set.range Y)) x) :
    ∃ F : Family d K, F ≠ 0 ∧ F.natDegree = (minpoly (adjoin K (Set.range Y)) x).natDegree ∧
      F.eval₂ (MvPolynomial.aeval Y).toRingHom x = 0 := by
  let B := adjoin K (Set.range Y)
  let e : Functions d K ≃+* B := hi.aevalEquivField.toRingEquiv
  let Q := (minpoly B x).map e.symm.toRingHom
  have hq : Q ≠ 0 := (Polynomial.map_ne_zero_iff e.symm.injective).mpr (minpoly.ne_zero hx)
  have he : Q.eval₂ ((algebraMap B _).comp e.toRingHom) x = 0 := by
    unfold Q
    rw [eval₂_map,RingHom.comp_assoc,
      show e.toRingHom.comp e.symm.toRingHom = RingHom.id B from RingHom.ext e.apply_symm_apply,
      RingHom.comp_id]
    exact minpoly.aeval B x
  let F := IsLocalization.integerNormalization (Params d K)⁰ Q
  obtain ⟨b,hb,hg⟩ := IsLocalization.integerNormalization_spec (Params d K)⁰ Q
  have hc : algebraMap (Params d K) (Functions d K) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.ne_zero hb)
  have hg' : generic F = C (algebraMap (Params d K) (Functions d K) b) * Q := by
    change generic F = _ at hg
    rw [hg,← smul_eq_C_mul,algebraMap_smul]
  refine ⟨F,?_,?_,?_⟩
  · have hne : generic F ≠ 0 := hg'.symm ▸ mul_ne_zero (C_ne_zero.mpr hc) hq
    exact fun h => hne (by simp [h,generic])
  · rw [← generic_degree,hg',natDegree_C_mul hc]
    exact natDegree_map_eq_of_injective e.symm.injective _
  · have hv := IsLocalization.integerNormalization_eval₂_eq_zero (Params d K)⁰ _ _ he
    rw [show ((algebraMap B (Functions s K)).comp e.toRingHom).comp
        (algebraMap (Params d K) (Functions d K)) = (MvPolynomial.aeval Y).toRingHom from
      RingHom.ext fun p => hi.aevalEquivField_algebraMap_apply_coe p] at hv
    exact hv

end RPH.BoundaryFull
