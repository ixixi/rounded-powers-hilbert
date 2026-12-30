module

public import RPH.RootFamilies
public import RPH.Small
public import RPH.Parameters

@[expose] public section


/-! Selecting a residue without replacing the true time by the subsequence
index. Rational coordinates remain small over the fixed number field. -/
noncomputable section
open Filter Height RPH.Bounds
open scoped Classical
namespace RPH.Series
variable {K : Type} [Field K] [NumberField K] {k D M : ℕ}

theorem rat_bound (K : Type) [Field K] [NumberField K] (q : ℚ) :
    logHeight₁ (algebraMap ℚ K q) ≤ (Module.finrank ℚ K : ℝ) * (logHeight₁ q + logHeight₁ q) := by
  have h : (1:ℝ) ≤ (q.den:ℝ) := by exact_mod_cast q.den_pos
  have hn : logHeight₁ (q.num:ℚ) ≤ logHeight₁ q := by
    rw [Small.int_height]
    conv_rhs => rw [logHeight₁_eq_log_mulHeight₁,Rat.mulHeight₁_eq_max]
    apply Real.log_le_log (lt_max_of_lt_right zero_lt_one)
    push_cast
    exact max_le_max (by simp) h
  have hd : logHeight₁ ((q.den:ℤ):ℚ) ≤ logHeight₁ q := by
    rw [Small.int_height]
    conv_rhs => rw [logHeight₁_eq_log_mulHeight₁,Rat.mulHeight₁_eq_max]
    apply Real.log_le_log (lt_max_of_lt_right zero_lt_one)
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg _),max_eq_left h]
    exact le_max_right _ _
  rw [eq_ratCast,Rat.cast_def,div_eq_mul_inv,← Int.cast_natCast]
  apply (logHeight₁_mul_le _ _).trans
  rw [logHeight₁_inv,Small.int_cast_height K,Small.int_cast_height K,← mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add hn hd) (by positivity)

theorem select_residue {m : ℕ → ℕ} (hm : StrictMono m) (hM : 0 < M) :
    ∃ c < M, ∃ u r : ℕ → ℕ, StrictMono u ∧ StrictMono r ∧
      m ∘ r = (fun n => M*u n + c) := by
  let v (n : ℕ) : Fin M := ⟨m n % M,Nat.mod_lt _ hM⟩
  have h : ∃ c, ∃ᶠ n in atTop, v n = c := by
    by_contra! h
    obtain ⟨n,hn⟩ := (eventually_all.mpr h).exists
    exact hn (v n) rfl
  obtain ⟨c,hc⟩ := h
  obtain ⟨r,hr,he⟩ := extraction_of_frequently_atTop hc
  let u n := m (r n) / M
  have eq (n) : m (r n) = M*u n + c.val := by
    rw [← (show m (r n) % M = c.val from congrArg Fin.val (he n))]
    exact (Nat.div_add_mod _ _).symm
  refine ⟨c.val,c.isLt,u,r,?_,hr,funext eq⟩
  intro i j hij
  have ht := hm (hr hij)
  rw [eq,eq] at ht
  exact lt_of_not_ge (fun h => ht.not_ge (Nat.add_le_add_right (Nat.mul_le_mul_left M h) _))

theorem sample_parameters {a : ℕ → Fin k → ℝ} {m : ℕ → ℕ} {z : ℕ → Fin k → ℤ}
    {Q : ℕ → Family k ℚ} {y : ℕ → ℚ} (hs : samples a D m z Q y) (K : Type)
    [Field K] [NumberField K] {r u : ℕ → ℕ} (hr : StrictMono r) (hu : StrictMono u)
    (hM : 0 < M) {c : ℕ} (he : m ∘ r = fun n => M*u n+c) (i : Index k) :
    Sublinear u (fun n => logHeight₁ (algebraMap ℚ K (coordinates (Q (r n)) i))) := by
  have ht := (hs.2.2.2.1 i).restrict hr
  rw [he] at ht
  have hr' := Small.rescale hM hu.tendsto_atTop (fun _ => Parameters.log_nonneg _) ht
  exact ((hr'.add hr').const_mul (Module.finrank ℚ K)).mono
    (fun _ => Parameters.log_nonneg _) (fun _ => rat_bound K _)

end RPH.Series
