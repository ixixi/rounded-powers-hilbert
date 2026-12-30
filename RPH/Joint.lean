module

public import RPH.JointHeight
public import RPH.JointDisjoint

@[expose] public section

/-! The simultaneous symmetric-group theorem with moving coefficients. -/
noncomputable section
open Polynomial RPH.Groups Filter Height
open scoped Classical
namespace RPH.Joint

variable {I : Type} [Fintype I] {k : ℕ} {x : ℝ}

def correction (x : ℝ) (m : ℕ) (c v : Coeff) : Coeff :=
  fun n a => v n a - c n a * ⌊(x^m)^(a.val+1)⌋

omit [Fintype I] in
theorem corrected (d : I → ℕ) (hd : ∀ i, 2 ≤ d i ∧ d i ≤ k)
    (m : ℕ) (c v : Coeff) (u : I → ℤ) (i : I) :
    specialize (factors d hd c (correction x m c v) u i) (floorSeq (consecutive x k) m) =
      rationalFamily (offset (v (d i)) (u i)) := by
  rw [factors,factor_spec]
  congr 1
  funext a
  have he : floorSeq (consecutive x k) m (a.castLE (hd i).2) = ⌊(x^m)^(a.val+1)⌋ := by
    rw [floorSeq_consecutive,Fin.val_castLE,← pow_mul,mul_comm]
  rw [he,offset,offset,correction]
  ring

theorem correction_bound (c v u : ℤ) (q E M : ℝ) (hc : |(c:ℝ)| ≤ M) (hE : 1 ≤ E)
    (hv : |(v:ℝ) - (c:ℝ)*q| ≤ E) (hu : |(u:ℝ)| ≤ E) :
    |((v - c * ⌊q⌋ + u : ℤ) : ℝ)| ≤ (M+2)*E := by
  have hm := (abs_nonneg _).trans hc
  have hq : |q - (⌊q⌋:ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    linarith [Int.lt_floor_add_one q]
  have hh : |(c:ℝ) * (q - (⌊q⌋:ℝ))| ≤ M := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hq).trans hc
  push_cast
  rw [show (v:ℝ) - c * (⌊q⌋:ℝ) = ((v:ℝ) - c*q) + c*(q - (⌊q⌋:ℝ)) by ring]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add hv hh)) hu).trans ?_
  nlinarith

theorem entries_bound (d : I → ℕ) (c : Coeff) :
    ∃ B : ℝ, ∀ (x : ℝ) (m : ℕ) (ε : ℝ), 0 < ε → ∀ (v : Coeff) (u : I → ℤ),
      (∀ i a, |(v (d i) a:ℝ) - (c (d i) a:ℝ)*(x^m)^(a.val+1)| ≤ Real.exp (ε*m)) →
      (∀ i, |(u i:ℝ)| ≤ Real.exp (ε*m)) →
      ∀ t, logHeight₁ (entry d (correction x m c v) u t) ≤ B + ε*m := by
  let z : (Σ i, Fin (d i)) → ℝ := fun t => |(c (d t.1) t.2:ℝ)|
  let M := ∑ t, z t
  have hm : 0 ≤ M := Finset.sum_nonneg (fun t _ => abs_nonneg _)
  refine ⟨Real.log (M+2),?_⟩
  rintro x m ε he v u hv hu ⟨i,a⟩
  have h1 : 1 ≤ Real.exp (ε*m) := Real.one_le_exp (by positivity)
  have hc : |(c (d i) a:ℝ)| ≤ M := Finset.single_le_sum (f := z)
    (fun t _ => abs_nonneg _) (Finset.mem_univ ⟨i,a⟩)
  rw [entry,Small.int_height,← Real.log_exp (ε*m),
    ← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  refine max_le ?_ (one_le_mul_of_one_le_of_one_le (by linarith) h1)
  unfold offset correction
  apply correction_bound _ _ _ _ _ _ hc h1 (hv i a)
  split_ifs
  · exact hu i
  · simpa using (le_trans zero_le_one h1)

theorem simultaneous [Nonempty I] (U : Uniform (consecutive x k))
    (d : I → ℕ) (hd : ∀ i, 2 ≤ d i ∧ d i ≤ k) (c : Coeff) (hc : ∀ i a, c (d i) a ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop, ∀ (v : Coeff) (u : I → ℤ), Distinct d u →
      (∀ i a, |(v (d i) a:ℝ) - (c (d i) a:ℝ)*(x^m)^(a.val+1)| ≤ Real.exp (ε*m)) →
      (∀ i, |(u i:ℝ)| ≤ Real.exp (ε*m)) →
      Direct d (fun i => rationalFamily (offset (v (d i)) (u i))) := by
  obtain ⟨B,hB⟩ := entries_bound d c
  obtain ⟨ε,he,hN⟩ := uniform_entry U d hd c hc B
  refine ⟨ε,he,?_⟩
  filter_upwards [hN] with m hm
  intro v u hu hv hb
  have h := hm (correction x m c v) u hu (hB x m ε he v u hv hb)
  simp only [corrected] at h
  exact h

end RPH.Joint
