module

public import RPH.OrderedSmallFieldBase

@[expose] public section


/-! Scalar extension commutes with the coefficient algebra and the open
obtained by inverting a single polynomial, including an empty index set. -/
noncomputable section
namespace RPH.Ordered.SmallField
open Geometric MvPolynomial
variable {V A B D : Type} [CommRing V] [CommRing A] [CommRing B] [CommRing D]

theorem transpose {i : V →+* A} {j : V →+* B} {u : A →+* D} {v : B →+* D}
    (h : Square i j u v) : Square j i v u := by
  refine ⟨h.comm.symm, ?_, fun e e' => h.ext e' e⟩
  intro Z _ f g he
  obtain ⟨t,ht,ht'⟩ := h.lift g f he.symm
  exact ⟨t,ht',ht⟩

variable {ι K S : Type} [Field K] [Field S]

theorem coefficients (σ : K →+* S) :
    Square (C : K →+* MvPolynomial ι K) σ (map σ) C := by
  constructor
  · exact RingHom.ext (map_C σ)
  · intro Z _ f g he
    let h := eval₂Hom g (fun i => f (X i))
    refine ⟨h, MvPolynomial.ringHom_ext ?_ ?_, RingHom.ext (eval₂Hom_C _ _)⟩
    · intro r
      rw [RingHom.comp_apply, map_C]
      exact (eval₂Hom_C _ _ _).trans (DFunLike.congr_fun he.symm r)
    · intro i
      rw [RingHom.comp_apply, map_X]
      exact eval₂Hom_X' _ _ _
  intro Z _ f g hf hg
  apply MvPolynomial.ringHom_ext (fun r => DFunLike.congr_fun hg r)
  intro i
  simpa using DFunLike.congr_fun hf (X i)

theorem localized_coefficients (σ : K →+* S) (r : MvPolynomial ι K)
    (U W : Type) [CommRing U] [CommRing W] [Algebra (MvPolynomial ι K) U]
    [Algebra (MvPolynomial ι S) W] [IsLocalization.Away r U]
    [IsLocalization.Away (map σ r) W] :
    ∃ b : U →+* W, Square (map σ) (algebraMap (MvPolynomial ι K) U) (algebraMap (MvPolynomial ι S) W) b ∧
      Square ((algebraMap (MvPolynomial ι K) U).comp C) σ b ((algebraMap (MvPolynomial ι S) W).comp C) := by
  obtain ⟨b,h⟩ := localized (map σ) r U W
  exact ⟨b,h,transpose ((transpose (coefficients σ)).paste h)⟩

abbrev Away (r : MvPolynomial ι K) := Localization.Away r

def OpenChange (σ : K →+* S) (r : MvPolynomial ι K) (t : MvPolynomial ι S) : Prop :=
  map σ r = t ∧ t ≠ 0 ∧ IsUnit (algebraMap (MvPolynomial ι S) (Away t) t) ∧
  ∃ b : Away r →+* Away t, Square (map σ) (algebraMap (MvPolynomial ι K) (Away r)) (algebraMap (MvPolynomial ι S) (Away t)) b ∧
    Square ((algebraMap (MvPolynomial ι K) (Away r)).comp C) σ b ((algebraMap (MvPolynomial ι S) (Away t)).comp C)

theorem open_change (σ : K →+* S) {r : MvPolynomial ι K} {t : MvPolynomial ι S}
    (hr : r ≠ 0) (he : map σ r = t) : OpenChange σ r t := by
  subst t
  exact ⟨rfl,(map_ne_zero_iff _ (map_injective σ σ.injective)).mpr hr,
    IsLocalization.Away.algebraMap_isUnit _, localized_coefficients σ r _ _⟩

theorem open_nonzero {σ : K →+* S} {r : MvPolynomial ι K} {t : MvPolynomial ι S}
    (h : OpenChange σ r t) : r ≠ 0 := by
  exact fun e => h.2.1 (by rw [← h.1,e,map_zero])

end RPH.Ordered.SmallField
