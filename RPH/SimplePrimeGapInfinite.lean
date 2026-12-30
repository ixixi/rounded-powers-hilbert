module

public import RPH.SimplePrimeGapArch
public import RPH.DiscFields

@[expose] public section


/-! The three prime sums for gaps below an infinite threshold. -/
noncomputable section
open Filter RPH.Applications RPH.VojtaUse
open scoped Classical Topology
namespace RPH.SimplePrime

theorem combine {m : ℕ → ℕ} {u v w : ℕ → ℝ}
    (h : Sublinear m (fun n => u n - v n)) (g : Sublinear m (fun n => v n - w n)) :
    Sublinear m (fun n => u n - w n) := by
  simpa only [sub_add_sub_cancel] using h.add g

theorem simple_of_positive {z : ℤ} (hz : 0 < logR1 z) :
    ∃ p : ℕ, p.Prime ∧ z.natAbs.factorization p = 1 := by
  by_contra! h
  have he : R1 z = 1 := by
    refine Finset.prod_eq_one fun p hp => False.elim ?_
    obtain ⟨hp,hf⟩ := Finset.mem_filter.mp hp
    exact h p (Nat.prime_of_mem_primeFactors hp) hf
  simp [logR1,he] at hz

theorem simple_eventually {z : ℕ → ℤ} {u : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (hu : ∀ᶠ n in atTop, n*C ≤ u n)
    (h : Sublinear id (fun n => logR1 (z n) - u n)) :
    ∀ᶠ n in atTop, ∃ p : ℕ, p.Prime ∧ (z n).natAbs.factorization p = 1 := by
  filter_upwards [hu,h.eventually (lt_mem_nhds (neg_lt_zero.mpr hC)),eventually_gt_atTop 0]
    with n hn hh hp
  apply simple_of_positive
  have hh' := (lt_div_iff₀ (show 0 < (n:ℝ) by positivity)).mp
    (show -C < (logR1 (z n) - u n) / (n:ℝ) from hh)
  linarith

def GapFormula (x : ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < gap x n) ∧
  Sublinear id (fun n => Real.log |(gap x n : ℝ)| - n*Real.log x) ∧
  Sublinear id (fun n => logR1 (gap x n) - n*Real.log x) ∧
  Sublinear id (fun n => logsf (gap x n) - n*Real.log x) ∧
  Sublinear id (fun n => lograd (gap x n) - n*Real.log x) ∧
  ∀ᶠ n in atTop, ∃ p : ℕ, p.Prime ∧ (gap x n).natAbs.factorization p = 1

theorem gap_infinite (hs : OAI.NumberTheory.Vojta.Setup) (ht : Truncated)
    (hr : LogForm.RegularFactorial) {x : ℝ} (hx : 1 < x) (ha : IsAlgebraic ℚ x)
    (hi : Disc.InfiniteThreshold x) : GapFormula x := by
  obtain ⟨K,_,_,f,hpos,_,hw⟩ := Disc.full (d := 2) (by decide) hx ha hi
  have hu := Disc.fixed_infinite hs ht hr (d := 2) (by decide) hx ha hi gapPoly
    gapPoly_squarefree
  simp only [gapPoly_eval] at hu
  obtain ⟨hne,h₁,hsf,hrad⟩ := hu
  have hlog : Sublinear id (fun n => Real.log |(gap x n : ℝ)| - n*Real.log x) := by
    apply sublinear_residues f.pos
    intro c hc
    have hm : StrictMono (fun n => f.M*n+c) :=
      fun _ _ h => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h f.pos) _
    exact gap_arch hx f hpos hc (fullSplit (hw c)) 0 rfl (hm.tendsto_atTop.eventually hne)
  exact ⟨hne.mono fun n hn => (gap_bounds hx n).1.lt_of_ne hn.symm,
    hlog,combine h₁ hlog,combine hsf hlog,combine hrad hlog,
    simple_eventually (Real.log_pos hx) (Eventually.of_forall fun _ => le_rfl)
      (combine h₁ hlog)⟩

theorem gap_three_halves (hs : OAI.NumberTheory.Vojta.Setup) (ht : Truncated)
    (hr : LogForm.RegularFactorial) : GapFormula (3/2) :=
  gap_infinite hs ht hr (by norm_num)
    (by simpa using (isAlgebraic_ratCast ℚ (A := ℝ) (3/2))) Disc.three_halves_infinite

end RPH.SimplePrime
