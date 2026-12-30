module

public import RPH.LogChart

@[expose] public section


/-! Evaluation of regular sections in the model frames outside the chosen
places, and in the generator metric on the projective lines inside. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.Box RPH.Moving RPH.Projection RPH.ModelHeight
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K : Type} [Field K] [NumberField K]

/-- A coefficient is integral if its product by a model unit is integral. -/
theorem model_unit (v : FinitePlace K) (x : K)
    (u : (Ov v.maximalIdeal)ˣ)
    (hx : algebraMap K (Kv v.maximalIdeal) x * (u.val : Kv v.maximalIdeal) ∈ Ov v.maximalIdeal) :
    v x ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  apply Valued.toNormedField.norm_le_one_iff.mpr
  change algebraMap K (Kv v.maximalIdeal) x ∈ Ov v.maximalIdeal
  have hu : (u.val : Kv v.maximalIdeal) * (u⁻¹.val : Kv v.maximalIdeal) = 1 :=
    congrArg Subtype.val u.val_inv
  have h := (Ov v.maximalIdeal).mul_mem _ _ hx u⁻¹.val.property
  rwa [mul_assoc,hu,mul_one] at h

/-- Values of the regular sections for E₀, A₁ and the equation clearing
the pole. The equations for H₀ and D are units on the interior. -/
def IntegralValues (v : FinitePlace K) (j t u : K) (C C' : ℕ) : Prop :=
  let f := algebraMap K (Kv v.maximalIdeal)
  ∃ h d : (Ov v.maximalIdeal)ˣ,
    let e := f j * (h.val : Kv v.maximalIdeal)
    e ∈ Ov v.maximalIdeal ∧ f t ∈ Ov v.maximalIdeal ∧
    f u * e ^ C * f t * (d.val : Kv v.maximalIdeal) ^ C' ∈ Ov v.maximalIdeal

theorem integral_values (v : FinitePlace K) (j t u : K) (C C' : ℕ)
    (h : IntegralValues v j t u C C') :
    v j ≤ 1 ∧ v t ≤ 1 ∧ v (u * j ^ C * t) ≤ 1 := by
  obtain ⟨h,d,hj,ht,hu⟩ := h
  refine ⟨model_unit v j h hj,model_unit v t 1 ?_,model_unit v _ (h ^ C * d ^ C') ?_⟩
  · simpa using ht
  let f := algebraMap K (Kv v.maximalIdeal)
  change f (u * j ^ C * t) * (((h ^ C * d ^ C').val : _) : Kv v.maximalIdeal) ∈ _
  rw [map_mul,map_mul,map_pow]
  change f u * f j ^ C * f t * ((h.val : Kv v.maximalIdeal) ^ C * (d.val : Kv v.maximalIdeal) ^ C') ∈ _
  change f u * (f j * (h.val : Kv v.maximalIdeal)) ^ C * f t * (d.val : Kv v.maximalIdeal) ^ C' ∈ _ at hu
  convert hu using 1
  rw [mul_pow]
  ring

variable {l : ℕ}

/-- The metric on O(∞) uses both homogeneous coordinates. -/
def infinityNorm (w : AbsoluteValue K ℝ) (z h : K) : ℝ :=
  w h / max (w h) (w (z*h))

omit [NumberField K] in
theorem infinity_norm (w : AbsoluteValue K ℝ) (z h : K) (hh : h ≠ 0) :
    infinityNorm w z h = (max 1 (w z))⁻¹ := by
  have hp := w.pos_iff.mpr hh
  have hm : max (w h) (w z * w h) = max 1 (w z) * w h := by
    rw [max_mul_of_nonneg _ _ hp.le,one_mul]
  rw [infinityNorm,map_mul,hm,div_mul_eq_div_div_swap,div_self hp.ne',one_div]

omit [NumberField K] in
theorem inside_bound (w : AbsoluteValue K ℝ) (z h : Fin l → K) (hh : ∀ i, h i ≠ 0)
    (J M : ℝ) (hle : J * (∏ i, infinityNorm w (z i) (h i)) ≤ M) :
    J ≤ M * (∏ i, max 1 (w (z i))) := by
  have hp : 0 < ∏ i, max 1 (w (z i)) :=
    Finset.prod_pos fun _ _ => zero_lt_one.trans_le (le_max_left _ _)
  simpa only [infinity_norm w _ _ (hh _),Finset.prod_inv_distrib,← div_eq_mul_inv,
    div_le_iff₀ hp] using hle

end RPH.LogForm
