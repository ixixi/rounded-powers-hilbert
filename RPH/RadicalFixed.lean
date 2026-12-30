module

public import RPH.Groups

@[expose] public section


/-! The fixed field in the independent-root model of the generic quintic. -/
noncomputable section
open Equiv MvPolynomial RPH.Groups
open scoped Classical
namespace RPH.Radical

variable {d : ℕ}

def elementaryMap (d : ℕ) : Functions d ℚ →+* Functions d ℚ :=
  IsFractionRing.lift (coeff_injective (Fintype.card_fin d) (RingEquiv.refl _))

theorem elementary_polynomial (p : Params d ℚ) :
    elementaryMap d (algebraMap (Params d ℚ) (Functions d ℚ) p) =
      coeffSubst (Fin d) (RingEquiv.refl _) p :=
  IsFractionRing.lift_algebraMap _ _

theorem elementary_range (p : Params d ℚ) (hp : p.IsSymmetric) :
    ∃ a, elementaryMap d a = algebraMap (Params d ℚ) (Functions d ℚ) p := by
  obtain ⟨a,ha⟩ := (esymmAlgHom_fin_bijective ℚ d).2 ⟨p,hp⟩
  refine ⟨algebraMap (Params d ℚ) _ a,?_⟩
  rw [elementary_polynomial]
  exact congrArg (algebraMap (Params d ℚ) (Functions d ℚ)) (congrArg Subtype.val ha)

theorem symmetric_multiple (q : Params d ℚ) (hq : q ≠ 0) :
    ∃ b : Params d ℚ, b ≠ 0 ∧ q ∣ b ∧ b.IsSymmetric := by
  refine ⟨∏ π : Perm (Fin d), rename π q,Finset.prod_ne_zero_iff.mpr ?_,?_,?_⟩
  · intro π _
    exact (map_ne_zero_iff _ (renameEquiv ℚ π).injective).mpr hq
  · have h := Finset.dvd_prod_of_mem (fun π : Perm (Fin d) => rename π q)
      (Finset.mem_univ (1 : Perm (Fin d)))
    change rename id q ∣ _ at h
    rwa [rename_id_apply] at h
  · intro σ
    rw [map_prod]
    apply Fintype.prod_equiv (Equiv.mulLeft σ)
    intro π
    exact rename_rename _ _ _

theorem fixed_field (z : Functions d ℚ) :
    (∀ π : Perm (Fin d), permuteRoots π z = z) ↔ ∃ a, elementaryMap d a = z := by
  let ι := algebraMap (Params d ℚ) (Functions d ℚ)
  have hi : Function.Injective ι := IsFractionRing.injective _ _
  constructor
  · intro h
    obtain ⟨p,q,hq,he⟩ := IsFractionRing.div_surjective (Params d ℚ) z
    have hn := nonZeroDivisors.ne_zero hq
    obtain ⟨b,hb,⟨c,hbc⟩,hs⟩ := symmetric_multiple q hn
    have hv : ι (p*c) = z * ι b := by
      rw [hbc,map_mul,map_mul,← mul_assoc,(div_eq_iff ((map_ne_zero_iff _ hi).mpr hn)).mp he]
    have hr : (p*c).IsSymmetric := by
      intro π
      apply hi
      have hm (r : Params d ℚ) : permuteRoots π (ι r) = ι (rename π r) := by
        rw [permuteRoots,IsFractionRing.ringEquivOfRingEquiv_algebraMap]
        rfl
      rw [← hm,hv,map_mul,h π,hm,hs π]
    obtain ⟨a,ha⟩ := elementary_range _ hr
    obtain ⟨b',hb'⟩ := elementary_range _ hs
    refine ⟨a/b',?_⟩
    rw [map_div₀,ha,hb']
    exact (div_eq_iff ((map_ne_zero_iff _ hi).mpr hb)).mpr hv
  · rintro ⟨a,rfl⟩ π
    obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective (Params d ℚ) a
    rw [map_div₀,map_div₀,elementary_polynomial,elementary_polynomial,permute_fixed,permute_fixed]

end RPH.Radical
