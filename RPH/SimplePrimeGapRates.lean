module

public import RPH.SimplePrimeGapSlices

@[expose] public section


/-! Reassembling the residue estimates in the time variable of the
exceptional base, without any recurrence assumption on the offsets. -/
noncomputable section
open NumberField Filter RPH.Applications RPH.VojtaUse
open scoped Classical Topology
namespace RPH.SimplePrime

theorem not_power_of_simple {z : ℤ}
    (h : ∃ p : ℕ, p.Prime ∧ z.natAbs.factorization p = 1)
    (y : ℤ) (d : ℕ) (hd : 2 ≤ d) : z ≠ y ^ d := by
  obtain ⟨p,_,hp⟩ := h
  rintro rfl
  rw [Int.natAbs_pow,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hp
  exact (show d ≠ 1 by omega) (Nat.eq_one_of_dvd_one ⟨_,hp.symm⟩)

namespace Gap
variable {K : Type} [Field K] [NumberField K] {β : ℝ} {x : K}
    (f : Frame (consecutive β 2) K) (he : f.incl x = (β : ℂ))
    (ht : Main.Pisot β ∨ Main.Salem β) (hrank : 2 < Main.threshold_rank β)

def prediction (s : K →ₐ[ℚ] ℂ) (x : K) (β : ℝ) (n : ℕ) : ℝ :=
  n * rate s x β (offsets β x n)

def Formula (s : K →ₐ[ℚ] ℂ) (x : K) (β : ℝ) : Prop :=
  Sublinear id (fun n => logR1 (gap β n) - prediction s x β n) ∧
  Sublinear id (fun n => logsf (gap β n) - prediction s x β n) ∧
  Sublinear id (fun n => lograd (gap β n) - prediction s x β n) ∧
  (∀ᶠ n in atTop, 0 < gap β n) ∧
  (∀ᶠ n in atTop, ∃ p : ℕ, p.Prime ∧ (gap β n).natAbs.factorization p = 1) ∧
  ∀ᶠ n in atTop, ∀ y : ℤ, ∀ d : ℕ, 2 ≤ d → gap β n ≠ y ^ d

include he ht hrank in
theorem from_rates
    (h : ∀ c < f.M, ∀ i : ℤ × ℤ, ∀ m : ℕ → ℕ, StrictMono m →
      (∀ n, offsets β x (f.M*m n+c) = i) →
      let y n := gap β (f.M*m n+c)
      let L : ℝ := f.M * rate f.incl x β i
      Tendsto (fun n => logR1 (y n) / (m n : ℝ)) atTop (𝓝 L) ∧
      Tendsto (fun n => logsf (y n) / (m n : ℝ)) atTop (𝓝 L) ∧
      Tendsto (fun n => lograd (y n) / (m n : ℝ)) atTop (𝓝 L)) :
    Formula f.incl x β := by
  let _ := f.galois
  have hf := offsets_finite f he ht
  have h₁ := residue_slope hf (rate f.incl x β) (fun n => logR1 (gap β n)) f.pos
    (fun c hc i m hm hi => (h c hc i m hm hi).1)
  have hs := residue_slope hf (rate f.incl x β) (fun n => logsf (gap β n)) f.pos
    (fun c hc i m hm hi => (h c hc i m hm hi).2.1)
  have hr := residue_slope hf (rate f.incl x β) (fun n => lograd (gap β n)) f.pos
    (fun c hc i m hm hi => (h c hc i m hm hi).2.2)
  obtain ⟨C,hC,hC'⟩ := positive_min hf (A := rate f.incl x β)
    (fun i => slope_pos he ht hrank i.1 i.2)
  have hp := simple_eventually hC (Eventually.of_forall hC') h₁
  refine ⟨h₁,hs,hr,?_,hp,hp.mono fun _ hn => not_power_of_simple hn⟩
  filter_upwards [hp] with n hn
  refine (gap_bounds (base_gt ht) n).1.lt_of_ne ?_
  intro hz
  obtain ⟨p,_,heq⟩ := hn
  simp [← hz] at heq

theorem prediction_salem (s : K →ₐ[ℚ] ℂ) (x : K) (h : Main.Salem β) (n : ℕ) :
    prediction s x β n = n * Real.log β := by
  simp [prediction,rate,slope,h]

theorem prediction_pisot (s : K →ₐ[ℚ] ℂ) (x : K) (h : Main.Pisot β) (n : ℕ) :
    prediction s x β n = n *
      (if b β x n ≠ 0 then Real.log β
      else if b β x (2*n) = 0 then Real.log (β*rho s x) - delta x
      else Real.log (β*rho s x)) := by
  have hn : ¬ Main.Salem β := by
    intro hs
    obtain ⟨y,hy,hy'⟩ := hs.2.2.2
    have he : y ≠ β := by
      rintro rfl
      rw [Complex.norm_real,Real.norm_of_nonneg (zero_lt_one.trans h.1).le] at hy'
      exact h.1.ne' hy'
    exact (h.2.2 y hy he).ne hy'
  simp only [prediction,rate,offsets,slope,hn,false_or]
  by_cases ha : b β x n ≠ 0 <;> by_cases hb : b β x (2 * n) = 0 <;> simp [ha,hb]

end Gap
end RPH.SimplePrime
