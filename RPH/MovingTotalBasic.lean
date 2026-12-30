module

public import RPH.Moving

@[expose] public section


/-! The total-degree filtration of the coefficient field and the subsequence
of successive dimensions used for moving bases. -/
noncomputable section
open Filter Module
open scoped Topology
namespace RPH.Moving.Total

/-- A strict relative increment bound holds beyond any prescribed cutoff. -/
theorem small_growth_after (s : ℕ → ℕ) (hs : ∀ u, 0 < s u) (D : ℕ)
    (hp : ∀ u, s u ≤ (u+1)^D) {a : ℝ} (ha : 0 < a) (N : ℕ) :
    ∃ u, N ≤ u ∧ (s (u+1):ℝ) - s u < a * s u := by
  by_contra! h
  let b := 1+a
  have hb : 1 < b := by unfold b; linarith
  have hge (u : ℕ) (hu : N ≤ u) : b^u ≤ b^N * (s u:ℝ) := by
    induction u, hu using Nat.le_induction with
    | base =>
      exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hs N)
    | succ u hu ih =>
      rw [pow_succ]
      refine (mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ b)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by unfold b; linarith [h u hu]) (by positivity)
  obtain ⟨u,hu,he⟩ := ((eventually_gt_atTop N).and
    ((tendsto_pow_const_div_const_pow_of_one_lt D hb).eventually_lt_const
      (show 0 < (b * b^N)⁻¹ by positivity))).exists
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.zero_le N |>.trans_lt hu).ne'
  have ht := (div_lt_iff₀ (by positivity : 0 < b^(j+1))).mp he
  rw [← div_eq_inv_mul,lt_div_iff₀ (by positivity : 0 < b * b^N),pow_succ] at ht
  have hj : b^j ≤ b^N * ((j+1:ℕ):ℝ)^D :=
    (hge j (Nat.le_of_lt_succ hu)).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hp j) (by positivity))
  apply ht.not_ge
  convert mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ b) using 1
  ring

/-- Choose one increasing sequence of degrees along which the dimension
ratio tends to one. The tolerance at the j-th step is 1/(j+1). -/
theorem growth_subsequence (s : ℕ → ℕ) (hs : ∀ u, 0 < s u) (D : ℕ)
    (hp : ∀ u, s u ≤ (u+1)^D) (hm : Monotone s) :
    ∃ r : ℕ → ℕ, StrictMono r ∧
      Tendsto (fun j => (s (r j+1):ℝ) / s (r j)) atTop (𝓝 1) := by
  let P := fun (j u : ℕ) => (s (u+1):ℝ) - s u < 1 / ((j:ℝ)+1) * s u
  obtain ⟨r,hr,h⟩ := diagonal id P (fun j N =>
    small_growth_after s hs D hp (by positivity : 0 < 1 / ((j:ℝ)+1)) (N+1))
  have ht : Tendsto (fun j : ℕ => 1 + 1 / ((j:ℝ)+1)) atTop (𝓝 1) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  refine ⟨r, hr, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_ ?_⟩
  · intro j
    exact (one_le_div (by exact_mod_cast hs (r j) : (0:ℝ) < s (r j))).mpr
      (by exact_mod_cast hm (Nat.le_succ (r j)))
  · intro j
    apply (div_le_iff₀ (by exact_mod_cast hs (r j) : (0:ℝ) < s (r j))).mpr
    have hj := (h j).2
    unfold P at hj
    linarith

variable {K E J : Type} [Field K] [Field E] [Algebra K E] [Fintype J]

/-- All exponent vectors with sum at most u, including the zero vector. -/
def powers (K : Type) [Field K] [Algebra K E] (a : J → E) (u : ℕ) : Submodule K E :=
  Submodule.span K ((fun e : J → ℕ => ∏ j, a j ^ e j) '' {e | ∑ j, e j ≤ u})

theorem one_mem (a : J → E) (u : ℕ) : (1:E) ∈ powers K a u :=
  Submodule.subset_span ⟨fun _ => 0, by simp, by simp⟩

/-- The box is used only to count a superset of the generators. -/
theorem le_box (a : J → E) (u : ℕ) : powers K a u ≤ Moving.powers K a u := by
  apply Submodule.span_mono
  rintro _ ⟨e,he,rfl⟩
  have h (j : J) : e j ≤ u :=
    (Finset.single_le_sum (f := e) (fun i _ => Nat.zero_le _) (Finset.mem_univ j)).trans he
  exact ⟨fun j => ⟨e j,Nat.lt_succ_of_le (h j)⟩, rfl⟩

theorem powers_finite (a : J → E) (u : ℕ) : Module.Finite K (powers K a u) := by
  let := Moving.powers_finite (K := K) a u
  exact Module.Finite.of_injective _ (Submodule.inclusion_injective (le_box a u))

theorem powers_pos (a : J → E) (u : ℕ) : 0 < Module.finrank K (powers K a u) := by
  let := powers_finite (K := K) a u
  exact Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨1,one_mem a u⟩,fun hz => one_ne_zero (congrArg Subtype.val hz)⟩

theorem powers_poly (a : J → E) (u : ℕ) :
    Module.finrank K (powers K a u) ≤ (u+1)^(Fintype.card J) := by
  let := Moving.powers_finite (K := K) a u
  exact (Submodule.finrank_mono (le_box a u)).trans (Moving.powers_poly a u)

theorem powers_increasing (a : J → E) : Monotone (powers K a) := by
  intro u v h
  apply Submodule.span_mono
  rintro _ ⟨e,he,rfl⟩
  exact ⟨e,le_trans (show ∑ j, e j ≤ u from he) h,rfl⟩

theorem powers_mono (a : J → E) : Monotone (fun u => Module.finrank K (powers K a u)) := by
  intro u v h
  let := powers_finite (K := K) a v
  exact Submodule.finrank_mono (powers_increasing a h)

theorem powers_mul (a : J → E) {u v : ℕ} {x y : E}
    (hx : x ∈ powers K a u) (hy : y ∈ powers K a v) : x * y ∈ powers K a (u+v) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e,he,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨f,hf,rfl⟩ := hy
      apply Submodule.subset_span
      refine ⟨fun j => e j + f j,?_,?_⟩
      · change ∑ j, (e j + f j) ≤ u+v
        rw [Finset.sum_add_distrib]
        exact Nat.add_le_add he hf
      · simp only [pow_add,Finset.prod_mul_distrib]
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add x y _ _ h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
    | smul c x _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ h₁ h₂ => rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
  | smul c x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h

theorem powers_step (a : J → E) (u : ℕ) (i : J) {x : E} (hx : x ∈ powers K a u) :
    x * a i ∈ powers K a (u+1) := by
  classical
  apply powers_mul a hx
  apply Submodule.subset_span
  exact ⟨fun j => if i = j then 1 else 0, by simp, by simp [apply_ite]⟩

theorem powers_subsequence (K : Type) [Field K] [Algebra K E] (a : J → E) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ Tendsto
      (fun j => (Module.finrank K (powers K a (r j+1)):ℝ) /
        Module.finrank K (powers K a (r j))) atTop (𝓝 1) :=
  growth_subsequence (fun u => Module.finrank K (powers K a u)) (powers_pos a)
    (Fintype.card J) (powers_poly a) (powers_mono a)

end RPH.Moving.Total
