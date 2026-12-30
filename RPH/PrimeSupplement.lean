module

public import RPH.CoeffPrimes

@[expose] public section


/-! Divisibility, the repeated-prime estimate on the original time scale,
and extension of data given only at the admissible times. -/
noncomputable section
open Filter Finset RPH.VojtaUse
open scoped Classical

namespace RPH.SimplePrime

theorem R1_dvd_sf (b : ℤ) : R1 b ∣ sf b := by
  unfold R1 sf
  apply prod_dvd_prod_of_subset
  intro p hp
  obtain ⟨h,e⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨h,e.symm ▸ odd_one⟩

theorem sf_dvd_rad (b : ℤ) : sf b ∣ rad b :=
  prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)

theorem divisibility_int (b : ℤ) :
    (R1 b : ℤ) ∣ (sf b : ℤ) ∧ (sf b : ℤ) ∣ (rad b : ℤ) :=
  ⟨Int.natCast_dvd_natCast.mpr (R1_dvd_sf b),Int.natCast_dvd_natCast.mpr (sf_dvd_rad b)⟩

theorem prime_data_neg (T : Finset ℕ) (b : ℤ) :
    R1 (-b) = R1 b ∧ sf (-b) = sf b ∧ rad (-b) = rad b ∧
    untruncated T (-b) = untruncated T b ∧ repeated T (-b) = repeated T b := by
  simp [R1,sf,rad,untruncated,repeated]

theorem prime_data_one (T : Finset ℕ) :
    R1 1 = 1 ∧ sf 1 = 1 ∧ rad 1 = 1 ∧ untruncated T 1 = 0 ∧ repeated T 1 = 0 := by
  simp [R1,sf,rad,untruncated,repeated]

theorem coefficientLog_one (k : ℕ) : coefficientLog (1 : MvPolynomial (Fin k) ℤ) = 0 := by
  simp [coefficientLog,MvPolynomial.support_one,MvPolynomial.coeff_one]

end RPH.SimplePrime

namespace RPH.Coeff
open SimplePrime

/-- The radical estimate has the opposite sign to the error in the upper
bound used by `repeated_small`. No further extraction is needed. -/
theorem agrees.repeated_small_id {b : ℕ → ℤ} {T : Finset ℕ}
    (h : agrees b (untruncated T)) : Sublinear id (fun m => repeated T (b m)) := by
  refine repeated_small strictMono_id T b ⟨fun m => untruncated T (b m) - lograd (b m),
    ?_,Eventually.of_forall fun m => ?_⟩
  · simpa only [neg_one_mul,neg_sub] using h.2.2.2.const_mul (-1)
  · exact le_of_eq (add_sub_cancel _ _).symm

variable {k J d : ℕ} {X : ℝ} {A : Fin J → Fin k → ℝ} {K : Type} [Field K] [NumberField K]
  (setup : OAI.NumberTheory.Vojta.Setup) (trunc : Truncated) (reg : LogForm.RegularFactorial)

theorem repeated_at_excluded (T : Finset ℕ) (m : ℕ) (b : ℤ)
    (h : ¬admissibleTime X A m) :
    repeated T (if admissibleTime X A m then b else 1) = 0 := by
  rw [ite_eq_right h]
  exact (prime_data_one T).2.2.2.2

include setup trunc reg in
theorem Data.repeated_primes
    (z : ℕ → Fin k → ℤ) (he : Sublinear id (fun n => logErrorAt (center X A) n (z n)))
    (G : ℕ → MvPolynomial (Fin k) ℤ) (hd : ∀ n, (G n).totalDegree ≤ d)
    (hg : ∀ n, Squarefree (MvPolynomial.map (algebraMap ℤ (AlgebraicClosure ℚ)) (G n)))
    (hx : Sublinear id (fun n => coefficientLog (G n)))
    (D : Data X A K) (i : independent A) (T : Finset ℕ)
    (ht : Weighted.Admissible D.frame (above K T)) :
    Sublinear id (fun m => repeated T
      (if admissibleTime X A m then MvPolynomial.eval (z m) (G m) else 1)) :=
  (Data.simple_primes setup trunc reg z he G hd hg hx D i T ht).repeated_small_id

include setup trunc reg in
/-- The data require a witness of admissibility. Only the two numerical
costs are extended by zero in the hypotheses. The degree bound may be zero. -/
theorem Data.simple_primes_on_good
    (z : ∀ m, admissibleTime X A m → Fin k → ℤ)
    (he : Sublinear id (fun m => if h : admissibleTime X A m then
      logErrorAt (center X A) m (z m h) else 0))
    (G : ∀ m, admissibleTime X A m → MvPolynomial (Fin k) ℤ)
    (hd : ∀ m h, (G m h).totalDegree ≤ d)
    (hg : ∀ m h, Squarefree (MvPolynomial.map (algebraMap ℤ (AlgebraicClosure ℚ)) (G m h)))
    (hx : Sublinear id (fun m => if h : admissibleTime X A m then coefficientLog (G m h) else 0))
    (D : Data X A K) (i : independent A) :
    let b m := if h : admissibleTime X A m then MvPolynomial.eval (z m h) (G m h) else (1 : ℤ)
    (∀ T : Finset ℕ, Weighted.Admissible D.frame (above K T) →
      agrees b (untruncated T) ∧ Sublinear id (fun m => repeated T (b m))) ∧
    (∀ c < D.frame.M, D.frame.W c = ⊤ →
      (∀ n, admissibleTime X A (D.frame.M*n+c)) ∧
      agrees (fun n => b (D.frame.M*n+c)) (fun a => Real.log |(a : ℝ)|)) ∧
    (Disc.InfiniteThreshold X → (∀ m, admissibleTime X A m) ∧
      agrees b (fun a => Real.log |(a : ℝ)|)) := by
  intro b
  let u m := if h : admissibleTime X A m then z m h else floorSeqAt (center X A) m
  let F m := if h : admissibleTime X A m then G m h else 1
  have hu : Sublinear id (fun m => logErrorAt (center X A) m (u m)) := by
    simpa only [u,apply_dite (logErrorAt (center X A) _),logErrorAt_floor] using he
  have hdeg (m) : (F m).totalDegree ≤ d := by
    unfold F
    split
    · exact hd _ _
    · rw [MvPolynomial.totalDegree_one]
      exact Nat.zero_le _
  have hsq (m) : Squarefree (MvPolynomial.map (algebraMap ℤ (AlgebraicClosure ℚ)) (F m)) := by
    unfold F
    split
    · exact hg _ _
    · rw [map_one]
      exact squarefree_one
  have hF : Sublinear id (fun m => coefficientLog (F m)) := by
    simpa only [F,apply_dite coefficientLog,coefficientLog_one] using hx
  have ev (m) : MvPolynomial.eval (u m) (F m) = b m := by
    by_cases h : admissibleTime X A m <;> simp [b,u,F,h]
  constructor
  · intro T ht
    have ha := Data.simple_primes setup trunc reg u hu F hdeg hsq hF D i T ht
    have eq : (fun m => if admissibleTime X A m then MvPolynomial.eval (u m) (F m) else 1) =
        b := by
      funext m
      rw [ev]
      by_cases h : admissibleTime X A m <;> simp [h,b]
    rw [eq] at ha
    exact ⟨ha,ha.repeated_small_id⟩
  constructor
  · intro c hc hw
    have good : D.frame.GoodAt c := by
      intro r π surj _ hk N _
      have hz : π = 0 := LinearMap.ker_eq_top.mp (hk.trans hw)
      have hempty : IsEmpty (Fin r) := by
        constructor
        intro j
        obtain ⟨v,hv⟩ := surj (fun _ => 1)
        rw [hz] at hv
        exact zero_ne_one (congrFun hv j : (0 : K) = 1)
      exact regularMap_empty _
    refine ⟨fun n => (D.admissible_progression i c n).mpr good,?_⟩
    simpa only [ev] using Data.simple_full setup trunc reg u hu F hdeg hsq hF D c hc hw
  · intro hi
    refine ⟨fun _ r hr => (hi r hr.1.1 hr.1.2).elim,?_⟩
    have hall (c : ℕ) (_ : c < D.frame.M) : D.frame.W c = ⊤ := by
      apply D.infinite _ i
      rintro ⟨n,hn⟩
      obtain ⟨hp,hn'⟩ := (Set.ext_iff.mp D.exceptional_set n).mpr hn
      exact hi n hp hn'
    simpa only [agrees,ev] using moving_full D.frame setup trunc reg D.rank_pos u hu F hdeg
      (fun m => squarefree_over K (F m) (hsq m)) ((coeff_small_iff F hdeg).mp hF) hall

end RPH.Coeff
