module

public import RPH.FiniteMatrixData

@[expose] public section


/-! Exact box sizes and the cost of the omitted columns, including empty boxes. -/
noncomputable section
open RPH.Laurent RPH.Box
open scoped Classical

namespace RPH.FiniteMatrix

abbrev V (B : ℕ) := region 1 1 1 B
abbrev W (B a : ℕ) := corrected 1 1 B (correction a)

theorem mem_V (B : ℕ) (u : ℤ) (i : ℕ) : ix u i ∈ V B ↔
    i ≤ B ∧ (i:ℤ)-B ≤ u ∧ u ≤ (B:ℤ)-i := by
  rw [V,region_eq (by decide) (by decide)]
  constructor
  · intro h
    have hl := h (0,false)
    have hr := h (0,true)
    simp [form_ix] at hl hr
    omega
  · rintro h ⟨k,b⟩
    rw [Fin.eq_zero k,form_ix]
    cases b <;> simp <;> omega

theorem card_V (B : ℕ) : (V B).card = (B+1)^2 := by
  rw [V,card_region]
  calc
    _ = ∑ i ∈ Finset.range (B+1), (2*(B-i)+1) := by
      refine Finset.sum_nbij' (fun I => I 0) (fun n _ => n) ?_ ?_ ?_ ?_ ?_
      · intro I h
        simpa [mem_degrees (by decide : 0 < 1),deg] using h
      · intro i h
        simpa [mem_degrees (by decide : 0 < 1),deg] using h
      · intro I _
        funext j
        rw [Fin.eq_zero j]
      · exact fun _ _ => rfl
      · intro I _
        simp [deg]
    _ = ∑ i ∈ Finset.range (B+1), (2*i+1) :=
      Finset.sum_range_reflect (fun i => 2*i+1) (B+1)
    _ = (B+1)^2 := by
      induction B with
      | zero => simp
      | succ b ih =>
        rw [Finset.sum_range_succ,ih]
        ring

theorem mem_W (B a : ℕ) (x : X) :
    x ∈ W B a ↔ a ≤ B ∧ x + ix (2*a) 0 ∈ V (B-a) := by
  rw [W,mem_corrected _ (by decide) (by decide),V,region_eq (by decide) (by decide)]
  constructor
  · intro h
    have h₁ := h (0,true)
    have h₂ := h (0,false)
    simp only [form_eq,correction,ite_true,Bool.false_eq_true,ite_false] at h₁ h₂
    refine ⟨by omega,?_⟩
    rintro ⟨j,b⟩
    rw [Fin.eq_zero j,map_add,form_ix,form_eq]
    cases b <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;> omega
  · rintro ⟨ha,h⟩ ⟨j,b⟩
    rw [Fin.eq_zero j]
    have h' := h (0,b)
    rw [map_add,form_ix] at h'
    cases b <;> simp [correction] at h' ⊢ <;> omega

theorem W_shift (B a : ℕ) :
    W B a = if a ≤ B then (V (B-a)).image (· + ix (-(2*a)) 0) else ∅ := by
  ext x
  rw [mem_W]
  have h : ix (2*a) 0 + ix (-(2*a)) 0 = 0 := by
    rw [ix_add,add_neg_cancel,zero_add]
    rfl
  split
  · rename_i ha
    rw [and_iff_right ha,Finset.mem_image]
    exact ⟨fun hx => ⟨_,hx,by rw [add_assoc,h,add_zero]⟩, by
      rintro ⟨y,hy,rfl⟩
      rwa [add_assoc,add_comm (ix (-(2*a)) 0),h,add_zero]⟩
  · rename_i ha; simp [ha]

theorem card_W (B a : ℕ) : (W B a).card = (B+1-a)^2 := by
  rw [W_shift]
  split
  · rw [Finset.card_image_of_injective _ (add_left_injective _),card_V]
    congr 1
    omega
  · rw [show B+1-a = 0 by omega]
    simp

def omitted (B a : ℕ) (v : Fin 3) := (W B a).image (· + a • top v)

theorem omitted_subset (B a : ℕ) (v : Fin 3) : omitted B a v ⊆ V B :=
  fits (correction a) (by decide) (by decide)
    (fun j => (max_power v a j).1 _ (lead v a).1) B

theorem card_omitted (B a : ℕ) (v : Fin 3) :
    (omitted B a v).card = (B+1-a)^2 := by
  rw [omitted,Finset.card_image_of_injective _ (add_left_injective _),card_W]

theorem deleted_weight (B a : ℕ) :
    (∑ v, ∑ x ∈ omitted B a v, weight v x) = (a : ℤ) * ((B+1-a : ℕ) : ℤ)^2 := by
  have hs (v : Fin 3) : (∑ x ∈ omitted B a v, weight v x) =
      ∑ x ∈ W B a, (weight v x + a * weight v (top v)) := by
    rw [omitted,Finset.sum_image (add_left_injective _).injOn]
    apply Finset.sum_congr rfl; intro x _
    rw [map_add,map_nsmul,nsmul_eq_mul]
  have h (x : X) : ∑ v, weight v x = 0 := by
    rw [Fin.sum_univ_three]
    change sign 0 * tor x 0 + sign 1 * tor x 0 + sign 2 * tor x 0 = 0
    norm_num [sign]
  simp_rw [hs]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_add_distrib,h,← Finset.mul_sum,total_weight]
  simp [card_W,mul_comm]

end RPH.FiniteMatrix
