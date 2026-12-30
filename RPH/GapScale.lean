module

public import RPH.GapArchPair
public import RPH.Weighted

@[expose] public section


/-! Computing a maximal local weight on a torus with no free coordinates. -/
noncomputable section
open NumberField Finset RPH.Edge RPH.Moving RPH.Weighted RPH.Laurent
open RPH.GenericLaurent RPH.GenericWeights RPH.Projection RPH.WeightedTranslation AddMonoidAlgebra
open scoped Classical
namespace RPH.SimplePrime.Gap

variable {K : Type} [Field K] [NumberField K] {x : K}
    {k c p : ℕ} {a : ℕ → Fin k → ℝ} (f : LocalFrame a K)
    (P : Split (f.W c) p 0) {S : Finset (FinitePlace K)} (v : Moving.Place S)

def scale (r : ℝ) : ℝ := f.M * (weight v * r / Module.finrank ℚ K)

theorem scale_mono : Monotone (scale f v) := by
  have hw : 0 ≤ weight v := by
    cases v with
    | inl w => exact Nat.cast_nonneg _
    | inr => exact zero_le_one
  exact fun _ _ h => mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hw) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

theorem scale_zero : scale f v 0 = 0 := by simp [scale]

theorem weight_one {w : Roots x → Fin f.s → ℤ} (hw : ∀ i, f.value (w i) = i.val ^ f.M)
    (i : Roots x) :
    omega f 0 v (exponent (w i) 0) = scale f v (Real.log (absolute v i.val)) := by
  change localLog v (f.value (w i)) = _
  rw [hw,local_pow]
  rfl

theorem weight_two {w : Roots x → Fin f.s → ℤ} (hw : ∀ i, f.value (w i) = i.val ^ f.M)
    (i j : Roots x) :
    omega f 0 v (exponent (w i + w j) 0) =
      scale f v (Real.log (absolute v i.val) + Real.log (absolute v j.val)) := by
  have h : (exponent (w i + w j) 0 : Exponent f.s 0) =
      exponent (w i) 0 + exponent (w j) 0 := rfl
  rw [h,map_add,weight_one f v hw,weight_one f v hw]
  unfold scale
  ring

theorem transform_zero_dim (F : RingOf K f.s 0) : transform f K P v F = F := by
  have h : chartAt f K P v = 0 := funext (fun _ => funext (fun i => Fin.elim0 i))
  rw [transform,h,translate_apply]
  induction F using AddMonoidAlgebra.induction with
  | zero => exact map_zero _
  | single_add x a F _ _ ih =>
    let u := ofLex (ofLex x).1
    let I := ofLex (ofLex x).2
    change forward _ (single (exponent u I) a + F) = single (exponent u I) a + F
    rw [map_add,ih,single_eq]
    simp only [map_mul,forward_constant,GenericTranslation.mon,GenericTranslation.powProduct,map_prod,map_pow,forward_torus,
      forward_affine,Pi.zero_apply,zero_smul,Finset.sum_const_zero,add_zero]

theorem theta_of_max {F : RingOf K f.s 0} (r : ℝ)
    (h : ∀ u ∈ F.coeff.support, omega f 0 v u ≤ scale f v r)
    (he : ∃ u ∈ F.coeff.support, omega f 0 v u = scale f v r) :
    theta f P v F = scale f v r := by
  obtain ⟨u,hu,e⟩ := he
  have hF : F ≠ 0 := by rintro rfl; simp at hu
  obtain ⟨b,hb,et⟩ := theta_leads f P hF v
  rw [transform_zero_dim] at hb
  exact et.trans (le_antisymm (h b hb.1) (e.symm.trans_le (hb.weight u hu)))

theorem delta_admissible {w : Roots x → Fin f.s → ℤ}
    (hw : ∀ i, f.value (w i) = i.val ^ f.M) (hS : Weighted.Admissible f S) :
    delta x = (∑ v : ↥S, atDelta (fun i : Roots x => i.val) v.val) / Module.finrank ℚ K := by
  rw [delta_sum x S]
  · congr 1
    exact (Finset.sum_attach S _).symm.trans (by simp)
  intro v hv i
  have h := hS v hv (w i)
  rw [hw,map_pow] at h
  exact (pow_left_inj₀ (v.val.nonneg _) zero_le_one f.pos.ne').mp (h.trans (one_pow _).symm)

end RPH.SimplePrime.Gap
