module

public import RPH.Linear

@[expose] public section


/-! Choose coordinates complementary to the projection. The resulting
affine change is invertible over the ground field, also in dimension zero. -/
noncomputable section
open Matrix MvPolynomial
namespace RPH.PointAffine
variable {K : Type} [Field K] {k l : ℕ}
variable (A : Matrix (Fin l) (Fin k) K) (b : Fin l → K)

/-- The component in the kernel is obtained by subtracting a section. -/
def split (B : Matrix (Fin k) (Fin l) K) (h : A * B = 1) :
    (Fin k → K) ≃ₗ[K] (LinearMap.ker A.mulVecLin × (Fin l → K)) where
  toFun v := (⟨v - B.mulVec (A.mulVec v),by
    rw [LinearMap.mem_ker,mulVecLin_apply,mulVec_sub,mulVec_mulVec,h,one_mulVec,sub_self]⟩,
    A.mulVec v)
  invFun z := z.1.val + B.mulVec z.2
  left_inv v := sub_add_cancel _ _
  right_inv := by
    rintro ⟨u,w⟩
    have hu : A.mulVec u.val = 0 := u.property
    apply Prod.ext
    · apply Subtype.ext
      change (u.val + B.mulVec w) - B.mulVec (A.mulVec (u.val + B.mulVec w)) = u.val
      rw [mulVec_add A,hu,mulVec_mulVec,h,one_mulVec,zero_add,add_sub_cancel_right]
    · change A.mulVec (u.val + B.mulVec w) = w
      rw [mulVec_add,hu,mulVec_mulVec,h,one_mulVec,zero_add]
  map_add' v w := by
    apply Prod.ext
    · apply Subtype.ext
      change (v+w) - B.mulVec (A.mulVec (v+w)) =
        (v-B.mulVec (A.mulVec v)) + (w-B.mulVec (A.mulVec w))
      rw [mulVec_add,mulVec_add]
      abel
    · exact mulVec_add A v w
  map_smul' c v := by
    apply Prod.ext
    · apply Subtype.ext
      change (c • v) - B.mulVec (A.mulVec (c • v)) = c • (v - B.mulVec (A.mulVec v))
      rw [mulVec_smul,mulVec_smul,smul_sub]
    · exact mulVec_smul A c v

theorem product_projection (hs : Function.Surjective A.mulVec) :
    ∃ e : (Fin k → K) ≃ (LinearMap.ker A.mulVecLin × (Fin l → K)),
      ∀ v, (e v).2 = A.mulVec v + b := by
  obtain ⟨B,h⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hs
  exact ⟨(split A B h).toEquiv.trans (Equiv.addRight (0,b)),fun _ => rfl⟩

theorem coordinates (hs : Function.Surjective A.mulVec) :
    ∃ e : (Fin k → K) ≃ₗ[K] (Fin (k-l) ⊕ Fin l → K),
      ∀ v i, e v (.inr i) = A.mulVec v i := by
  obtain ⟨B,h⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hs
  have he : LinearMap.range A.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr hs
  have hd := A.mulVecLin.finrank_range_add_finrank_ker
  rw [he,finrank_top,Module.finrank_pi,Module.finrank_pi,Fintype.card_fin,Fintype.card_fin] at hd
  let p : LinearMap.ker A.mulVecLin ≃ₗ[K] (Fin (k-l) → K) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_pi,Fintype.card_fin]; omega)
  let q := (split A B h).trans (p.prodCongr (LinearEquiv.refl K (Fin l → K)))
  exact ⟨q.trans (LinearEquiv.sumArrowLequivProdArrow _ _ K K).symm,fun _ _ => rfl⟩

section Substitution
variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H]

/-- Substitution along an affine map, allowing a sum of index sets. -/
def substitute (M : Matrix I J K) (a : I → K) : MvPolynomial I K →+* MvPolynomial J K :=
  eval₂Hom C (fun i => (∑ j, C (M i j) * X j) + C (a i))

omit [Fintype I] in
theorem substitute_comp (M : Matrix I J K) (a : I → K) (N : Matrix J H K) (c : J → K) :
    (substitute N c).comp (substitute M a) = substitute (M*N) (M.mulVec c+a) := by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp [substitute]
  intro i
  simp only [RingHom.comp_apply, substitute, eval₂Hom_X',eval₂Hom_C, map_add, map_sum,
    map_mul, mul_add,Finset.sum_add_distrib,add_assoc,Pi.add_apply,Matrix.mulVec,dotProduct]
  simp_rw [Finset.mul_sum,← mul_assoc,← map_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,← map_sum,← Matrix.mul_apply]

theorem substitute_id [DecidableEq I] :
    substitute (1 : Matrix I I K) 0 = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp [substitute]
  intro i
  simp [substitute,Matrix.one_apply]

def substituteEquiv [DecidableEq I] [DecidableEq J] (e : (J → K) ≃ₗ[K] (I → K))
    (a : I → K) : MvPolynomial I K ≃+* MvPolynomial J K :=
  RingEquiv.ofRingHom (substitute (LinearMap.toMatrix' e.toLinearMap) a)
    (substitute (LinearMap.toMatrix' e.symm.toLinearMap) (-e.symm a))
    (by rw [substitute_comp,← LinearMap.toMatrix'_comp,LinearEquiv.symm_comp,
        LinearMap.toMatrix'_id,LinearMap.toMatrix'_mulVec]
        simp [substitute_id])
    (by rw [substitute_comp,← LinearMap.toMatrix'_comp,LinearEquiv.comp_symm,
        LinearMap.toMatrix'_id,LinearMap.toMatrix'_mulVec]
        simp [substitute_id])

end Substitution

/-- In these coordinates the given pullback is exactly the inclusion of
the coefficient ring into a polynomial ring in k−l variables. -/
theorem polynomial_product (hs : Function.Surjective A.mulVec) :
    ∃ e : MvPolynomial (Fin (k-l)) (Params l K) ≃+* Params k K,
      ∀ p : Params l K, e (C p) = Linear.pull A b p := by
  obtain ⟨e,he⟩ := coordinates A hs
  let f := (sumRingEquiv K (Fin (k-l)) (Fin l)).symm.trans
    (substituteEquiv e (Sum.elim 0 b))
  have h : f.toRingHom.comp C = Linear.pull A b := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [f,substituteEquiv,substitute,Linear.pull]
    intro i
    simp [f,substituteEquiv,substitute,Linear.pull,LinearMap.toMatrix'_apply,he]
  exact ⟨f,DFunLike.congr_fun h⟩

end RPH.PointAffine
