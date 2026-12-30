module

public import RPH.GapSplit
public import RPH.SimplePrimeGapRobust
public import RPH.SimplePrimeFixed

@[expose] public section


/-! All residue classes outside the first exceptional progression. -/
noncomputable section
open Filter RPH.Projection RPH.Survivors
open scoped Classical
namespace RPH.SimplePrime.Gap

variable {K : Type} [Field K] [NumberField K] {X : ℝ} {x : K} {h c M : ℕ}

theorem off_classes (f : Frame (consecutive X 2) K) (he : f.incl x = (X : ℂ))
    (hx : 1 < X) (hm : Coeff.First X h) (hd : h ∣ f.M) (hrank : 2 < Main.threshold_rank (X^h))
    (hc : ¬ h ∣ c) :
    f.localFrame.W c = ⊤ ∨
      ∃ P : Split (f.localFrame.W c) 1 1, P.π = pick 2 (by decide : 0 < 2) ∧
        P.pick 0 = 0 ∧ RowsRobust f.localFrame P := by
  by_cases hs : h ∣ 2*c
  · obtain ⟨P,hP,hi⟩ := half_off f he hx hm hd hc hs
    exact Or.inr ⟨P,hP,hi,rows_robust f he hx hm hd hrank (by decide : 0 < 2)
      (step_two hm.1.1 hc hs) P hP⟩
  exact Or.inl (full_off f he hx hm hd hs)

theorem off_frame (hx : 1 < X) (ha : IsAlgebraic ℚ X) (hm : Coeff.First X h) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (f : Frame (consecutive X 2) K)
      (x : K), f.incl x = (X : ℂ) ∧ h ∣ f.M ∧ 0 < f.s := by
  obtain ⟨K,_,_,f,x,he,hd⟩ := Frame.exists_consecutive hx ha 2
  let _ := f.galois
  have hh := Coeff.first_collapse he hx hm
  rw [← hh] at hd
  exact ⟨K,inferInstance,inferInstance,f,x,he,(dvd_mul_left _ _).trans (hd hm.1.1),
    f.rank_pos (by decide) (fun i => one_lt_pow₀ hx (Nat.succ_ne_zero i.val))⟩

theorem eventually_off (hM : 0 < M) (hd : h ∣ M) {P : ℕ → Prop}
    (H : ∀ c < M, ¬ h ∣ c → ∀ᶠ n in atTop, P (M*n+c)) :
    ∀ᶠ n in atTop, ¬ h ∣ n → P n := by
  apply eventually_residues hM
  intro c hc
  simp only [Nat.dvd_add_right (dvd_mul_of_dvd_left hd _)]
  by_cases hn : h ∣ c
  · exact Eventually.of_forall fun _ h' => (h' hn).elim
  · exact (H c hc hn).mono fun _ hp _ => hp

theorem sublinear_off (hM : 0 < M) (hd : h ∣ M) {u : ℕ → ℝ}
    (H : ∀ c < M, ¬ h ∣ c → Sublinear id (fun n => u (M*n+c))) :
    Sublinear id (fun n => if h ∣ n then 0 else u n) := by
  apply sublinear_residues hM
  intro c hc
  simp only [Nat.dvd_add_right (dvd_mul_of_dvd_left hd _)]
  by_cases hn : h ∣ c
  · simp only [hn,↓reduceIte,Sublinear,zero_div]
    exact tendsto_const_nhds
  · simpa only [hn,↓reduceIte] using H c hc hn

end RPH.SimplePrime.Gap
