module

public import RPH.LogLaurent
public import RPH.LogEffective

@[expose] public section


/-! On a horizontal interior divisor, all Laurent functions over the
parameter field are regular. -/
noncomputable section
open IsLocalRing RPH.Laurent RPH.GenericLaurent RPH.GenericTranslation
open RPH.WeightedTranslation AddMonoidAlgebra
namespace RPH.LogForm
variable {E C L β : Type} [Field E] [CommRing C] [Field L] [Fintype β] {s l : ℕ}

theorem unit_off_boundary [Algebra C L] [IsLocalRing C] (d : β → C)
    (hd : IsUnit (∏ j, d j)) {x : L} (ht : TorusChart d x) :
    ∃ u : Cˣ, x = algebraMap C L u := by
  obtain ⟨a,ha,h⟩ := ht
  obtain ⟨u,hu⟩ := notMem_maximalIdeal.mp
    (mt (ha _ inferInstance) (notMem_maximalIdeal.mpr hd))
  rw [← hu] at h
  rcases h with h|h
  · exact ⟨u,h⟩
  refine ⟨u⁻¹,h.trans (inv_eq_of_mul_eq_one_right ?_)⟩
  rw [← map_mul,Units.mul_inv,map_one]

theorem regular_off_boundary [Algebra C L] [IsLocalRing C] (d : β → C)
    (hd : IsUnit (∏ j, d j)) {x : L} {z : C} (hx : AffineChart d x z) :
    x ∈ (algebraMap C L).range := by
  rcases hx with ⟨_,h⟩|⟨h,hz⟩
  · exact h
  obtain ⟨u,hu⟩ := unit_off_boundary d hd (x := x) ⟨z,hz,Or.inr h⟩
  exact ⟨u,hu.symm⟩

variable [Algebra (RingOf E s l) L] (γ : C →+* L)

theorem character_regular (t : Fin s → Cˣ)
    (ht : torusIn E L l = fun i => γ (t i)) (b : Fin s → ℤ) :
    characterIn E L l b ∈ γ.range := by
  let χ := characterIn E L (s := s) l
  have h₀ : χ 0 = 1 := character_zero
  have hm : ∀ a b, χ (a+b) = χ a * χ b := character_mul
  let G : AddSubgroup (Fin s → ℤ) :=
    { carrier := {a | ∃ u : Cˣ, χ a = γ u}
      zero_mem' := ⟨1,by rw [h₀,Units.val_one,map_one]⟩
      add_mem' := by
        rintro i j ⟨u,hu⟩ ⟨w,hw⟩
        exact ⟨u*w,by rw [hm,hu,hw,Units.val_mul,map_mul]⟩
      neg_mem' := by
        rintro i ⟨u,hu⟩
        have h : χ i * χ (-i) = 1 := by rw [← hm,add_neg_cancel,h₀]
        refine ⟨u⁻¹,mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h) ?_⟩
        rw [h,hu,← map_mul,Units.mul_inv,map_one] }
  have hb : b ∈ G := by
    have he : b = ∑ i, b i • (Pi.single i 1 : Fin s → ℤ) := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    rw [he]
    exact G.sum_mem (fun i _ => G.zsmul_mem ⟨t i,congrFun ht i⟩ _)
  obtain ⟨u,hu⟩ := hb
  exact ⟨u,hu.symm⟩

theorem laurent_regular [Algebra E L] [IsScalarTower E (RingOf E s l) L]
    (hE : ∀ x, algebraMap E L x ∈ γ.range)
    (t : Fin s → Cˣ) (ht : torusIn E L l = fun i => γ (t i))
    (hz : ∀ j, affineIn E L (l := l) s j ∈ γ.range) (x : RingOf E s l) :
    algebraMap (RingOf E s l) L x ∈ γ.range := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact γ.range.zero_mem
  | add _ _ h k => rw [map_add]; exact γ.range.add_mem h k
  | single x c =>
    let b := ofLex (ofLex x).1
    let I := ofLex (ofLex x).2
    rw [show single x c = _ from single_eq b I c,map_mul,← IsScalarTower.algebraMap_apply]
    apply γ.range.mul_mem (hE c)
    simp only [mon,powProduct,map_mul,map_prod,map_pow]
    exact γ.range.mul_mem (character_regular γ t ht b) (γ.range.prod_mem (fun i _ =>
      γ.range.pow_mem (hz i) _))

end RPH.LogForm
