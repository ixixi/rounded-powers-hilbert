module

public import RPH.RationalCoverSheets

@[expose] public section


/-! The intermediate punctured line and the reciprocal pair map. -/
noncomputable section
open Polynomial
namespace RPH.RationalCover

variable {f : ℂ[X]} {d N : ℕ} {V W : Finset ℂ}

/-- The deleted points in the intermediate line are the inverse image of the
deleted values in the bottom line. -/
def Over (f : ℂ[X]) (V W : Finset ℂ) : Prop :=
  ∀ z, z ∈ W ↔ f.eval z ∈ V

theorem Regular.exists_over (h : Regular f 1 V d) (hd : 0 < d) :
    ∃ W, Over f V W := by
  obtain ⟨t, ht⟩ := V.finite_toSet.exists_notMem
  obtain ⟨z, _⟩ := h.surjective hd ⟨t, ht⟩
  refine ⟨(finite_compl z).toFinset, fun x => ?_⟩
  simp [locus]

theorem Over.compl_eq (hw : Over f V W) : (↑W : Set ℂ)ᶜ = locus f 1 V := by
  ext x
  simp [locus, hw x]

def Over.middle (hw : Over f V W) : Base W ≃ₜ Total f 1 V :=
  Homeomorph.setCongr hw.compl_eq

theorem reciprocal (hp : (2 : ℂ) ∈ W) (hm : (-2 : ℂ) ∈ W) :
    Regular (X ^ 2 + 1) X W 2 := by
  refine regular_of_degree (by decide) ?_ ?_ ?_
  · intro t
    have he : ((X : ℂ[X]) ^ 2 + 1).natDegree = 2 := by
      rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
      rw [natDegree_X_pow, natDegree_one]
      decide
    rw [natDegree_sub_eq_left_of_natDegree_lt, he]
    exact (natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_X, he]; decide)
  · intro t z h e
    rw [eval_sub, eval_add, eval_pow, eval_X, eval_one, eval_mul, eval_C, eval_X] at h
    rw [map_sub, map_add, derivative_X_pow, derivative_one, add_zero, derivative_C_mul,
      derivative_X, mul_one, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_C] at e
    norm_num at e
    have he : (z - 1) * (z + 1) = 0 := by linear_combination z * e - h
    apply t.property
    rcases mul_eq_zero.mp he with h1 | h1
    · have ht : t.val = 2 := by linear_combination 2 * h1 - e
      exact ht.symm ▸ hp
    · have ht : t.val = -2 := by linear_combination 2 * h1 - e
      exact ht.symm ▸ hm
  · intro t z he hz
    rw [eval_X] at hz
    subst z
    simp at he

abbrev pairP (N : ℕ) : ℂ[X] := power (X ^ 2 + 1) N
abbrev pairQ (N : ℕ) : ℂ[X] := power X N

theorem Over.inner (hw : Over f V W) (hp : f.eval 2 ∈ V) (hm : f.eval (-2) ∈ V)
    (hN : 0 < N) : Regular (pairP N) (pairQ N) W (2 * N) :=
  (reciprocal ((hw 2).mpr hp) ((hw (-2)).mpr hm)).pow (by decide) pole_avoid hN

theorem pair_ratio {z : ℂ} (h : (pairQ N).eval z ≠ 0) :
    (pairP N).eval z / (pairQ N).eval z = z ^ N + (z ^ N)⁻¹ := by
  rw [pairQ, power_eval, eval_X] at h
  rw [pairP, pairQ, power_eval, power_eval, eval_X, eval_add, eval_one, eval_pow, eval_X,
    add_div, one_div, sq, mul_div_cancel_right₀ _ h]

def Over.project (hw : Over f V W) (N : ℕ) :
    Total (pairP N) (pairQ N) W → Base V :=
  projection f 1 V ∘ hw.middle ∘ projection (pairP N) (pairQ N) W

theorem Over.project_eval (hw : Over f V W) (a : Total (pairP N) (pairQ N) W) :
    (hw.project N a).val = f.eval (a.val ^ N + (a.val ^ N)⁻¹) := by
  change f.eval ((pairP N).eval a.val / (pairQ N).eval a.val) /
    eval ((pairP N).eval a.val / (pairQ N).eval a.val) (1 : ℂ[X]) = _
  rw [eval_one, div_one, pair_ratio a.property.1]

theorem Over.localProject (hw : Over f V W) (h : Regular f 1 V d)
    (hp : f.eval 2 ∈ V) (hm : f.eval (-2) ∈ V) (hN : 0 < N) :
    IsLocalHomeomorph (hw.project N) :=
  h.localProjection.comp (hw.middle.isLocalHomeomorph.comp
    (hw.inner hp hm hN).localProjection)

end RPH.RationalCover
