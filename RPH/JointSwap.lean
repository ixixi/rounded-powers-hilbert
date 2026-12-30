module

public import RPH.JointModel

@[expose] public section

/-! The target factor splits in independent roots. Their transposition fixes every coefficient. -/
noncomputable section
open Polynomial Equiv RPH.Groups
open scoped Classical
namespace RPH.Joint

variable {k d : ℕ} {K : Type} [Field K]

theorem generic_map_sep {d k : ℕ} {F : Family d ℚ}
    (f : Params d ℚ →+* Params k ℚ) (hf : Function.Injective f)
    (hp : 1 ≤ F.natDegree) (hs : (generic F).Separable) :
    (generic (F.map f)).Separable := by
  rw [generic,map_map]
  let j := (algebraMap _ (Functions k ℚ)).comp f
  have hj : Function.Injective j := (IsFractionRing.injective _ _).comp hf
  exact ((certificate_test F j hp).mp
    ((map_ne_zero_iff _ hj).mpr (certificate_ne F hp hs))).2

theorem sep_factor (hd : d ≤ k) (h : 0 < d) (c b : Fin d → ℤ) (hc : ∀ i, c i ≠ 0) :
    (generic (factor hd c b)).Separable := by
  have he : factor hd c b = (monicFamily (affine c b)).map
      (MvPolynomial.rename (Fin.castLE hd)).toRingHom := by
    rw [factor,monic_map]
    simp [affine]
  rw [he]
  exact generic_map_sep _ (MvPolynomial.rename_injective _ (Fin.castLE_injective _))
    (by rw [(affine_full c b hc).1]; exact h) (affine_full c b hc).2.1

theorem elem_prod (hd : d ≤ k) :
    monicFamily (elem hd) =
      ∏ i : Fin d, (X + C (MvPolynomial.X (i.castLE hd))) := by
  have hh := congrArg (Polynomial.map
    (MvPolynomial.rename (Fin.castLE hd) : Params d ℚ →ₐ[ℚ] Params k ℚ).toRingHom)
    (symmetric_family (Fintype.card_fin d))
  rw [monic_map,Polynomial.map_prod] at hh
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,Polynomial.map_add,
    map_X,map_C,MvPolynomial.rename_X] at hh
  exact hh

theorem factor_model (hd : d ≤ k) (c b : Fin d → ℤ) (hc : ∀ i, c i ≠ 0) :
    (factor hd c b).map (model hd c b).toRingHom = monicFamily (elem hd) := by
  rw [factor,monic_map]
  congr 1
  funext i
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,map_add,map_mul,
    map_intCast,model_first]
  have hc' : (c i : ℚ) ≠ 0 := by exact_mod_cast hc i
  have e : (c i : Params k ℚ) * MvPolynomial.C (c i : ℚ)⁻¹ = 1 := by
    rw [← map_intCast (MvPolynomial.C : ℚ →+* Params k ℚ),← map_mul,
      mul_inv_cancel₀ hc',map_one]
  rw [← mul_assoc,e,one_mul,sub_add_cancel]

def flip (hd : d ≤ k) (i j : Fin d) : Params k ℚ ≃+* Params k ℚ :=
  (MvPolynomial.renameEquiv ℚ (swap (i.castLE hd) (j.castLE hd))).toRingEquiv

theorem flip_X (hd : d ≤ k) (i j : Fin d) (a : Fin k) :
    flip hd i j (MvPolynomial.X a) =
      MvPolynomial.X (swap (i.castLE hd) (j.castLE hd) a) := MvPolynomial.rename_X _ _

theorem flip_first (hd : d ≤ k) (i j a : Fin d) :
    flip hd i j (MvPolynomial.X (a.castLE hd)) =
      MvPolynomial.X ((swap i j a).castLE hd) := by
  simp only [flip_X,swap_apply_def,(Fin.castLE_injective hd).eq_iff]
  split_ifs <;> rfl

theorem flip_elem (hd : d ≤ k) (i j a : Fin d) : flip hd i j (elem hd a) = elem hd a := by
  have he : (monicFamily (elem hd)).map (flip hd i j).toRingHom =
      monicFamily (elem hd) := by
    rw [elem_prod,Polynomial.map_prod]
    apply Fintype.prod_equiv (swap i j)
    intro l
    simp [flip_first]
  rw [monic_map] at he
  have h := congrArg (fun p : Family k ℚ => p.coeff (d-(a.val+1))) he
  simp only [coeff_family] at h
  exact h

theorem flip_model (hd : d ≤ k) (i j : Fin d) (c b : Fin d → ℤ) (p : Params k ℚ) :
    flip hd i j (model hd c b p) = model hd c b p := by
  have he : (flip hd i j).toRingHom.comp (model hd c b).toRingHom =
      (model hd c b).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [flip]
    · intro a
      by_cases h : a.val < d
      · let t : Fin d := ⟨a.val,h⟩
        change flip hd i j (model hd c b (MvPolynomial.X (t.castLE hd))) = _
        rw [model_first,map_mul,map_sub,map_intCast,flip_elem]
        have hC (x : ℚ) : flip hd i j (MvPolynomial.C x) = MvPolynomial.C x :=
          MvPolynomial.rename_C _ _
        rw [hC]
        exact (model_first hd c b t).symm
      · change flip hd i j (model hd c b (MvPolynomial.X a)) = model hd c b (MvPolynomial.X a)
        rw [model_tail hd c b a (by omega),flip_X,swap_apply_of_ne_of_ne (by intro eq; subst a; exact h i.isLt) (by intro eq; subst a; exact h j.isLt)]
  exact DFunLike.congr_fun he p

end RPH.Joint
