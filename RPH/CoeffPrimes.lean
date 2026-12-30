module

public import RPH.SimplePrimeEvalGlobal
public import RPH.SimplePrimeEvalHeight
public import RPH.CoeffRobust
public import RPH.CoeffCriterion
public import RPH.DiscFamily

@[expose] public section


/-! The multiplicity-one estimate for exactly the admissible times of a
coefficient array. The mask is constant on each progression of the frame. -/
noncomputable section
open Filter RPH.VojtaUse RPH.SimplePrime
open scoped Classical
namespace RPH.Coeff
variable {k J d : ℕ} {X : ℝ} {A : Fin J → Fin k → ℝ}
  {K : Type} [Field K] [NumberField K]

def admissibleTime (X : ℝ) (A : Fin J → Fin k → ℝ) (m : ℕ) : Prop :=
  ∀ h, First X h → passes X A h (m % h)

theorem Data.admissible_progression (D : Data X A K) (i : independent A) (c n : ℕ) :
    admissibleTime X A (D.frame.M*n+c) ↔ D.frame.GoodAt c := by
  constructor
  · intro h
    by_cases he : ∃ r, Exceptional D.f.incl D.x r
    · obtain ⟨r,hr⟩ := he
      obtain ⟨hr',hi,hd⟩ := (exceptional_iff _ D.nonzero r).mp hr
      have hp := Nat.pos_of_dvd_of_pos hd hr'
      have hm := least_exceptional _ D.nonzero hi hp
      rw [← D.exceptional_set] at hm
      apply (D.residue mixed fixed hm c).mpr
      refine ⟨i,?_⟩
      have ht := h _ hm
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (D.first hm).2.2.1 _),
        zero_add,Nat.mod_mod] at ht
      exact ht
    · exact D.infinite_good he i c
  · intro h r hr
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (D.first hr).2.2.1 _),
      zero_add,Nat.mod_mod]
    exact ((D.residue mixed fixed hr c).mp h).2

def agrees (b : ℕ → ℤ) (u : ℤ → ℝ) : Prop :=
    (∀ᶠ n in atTop, b n ≠ 0) ∧
    Sublinear id (fun n => logR1 (b n) - u (b n)) ∧
    Sublinear id (fun n => logsf (b n) - u (b n)) ∧
    Sublinear id (fun n => lograd (b n) - u (b n))

theorem agrees_at_one (T : Finset ℕ) : agrees (fun _ => 1) (untruncated T) := by
  simp [agrees, logR1, logsf, lograd, R1, sf, rad, untruncated, Sublinear]

variable (setup : OAI.NumberTheory.Vojta.Setup) (trunc : Truncated)
  (reg : LogForm.RegularFactorial)
  (z : ℕ → Fin k → ℤ) (he : Sublinear id (fun n => logErrorAt (center X A) n (z n)))
  (G : ℕ → MvPolynomial (Fin k) ℤ) (hd : ∀ n, (G n).totalDegree ≤ d)
  (hg : ∀ n, Squarefree (MvPolynomial.map (algebraMap ℤ (AlgebraicClosure ℚ)) (G n)))
  (hx : Sublinear id (fun n => coefficientLog (G n)))

include setup trunc reg he hd hg hx

/-- Replace excluded times by 1, which has no prime contributions. -/
theorem Data.simple_primes (D : Data X A K) (i : independent A)
    (T : Finset ℕ) (ht : Weighted.Admissible D.frame (above K T)) :
    agrees (fun m => if admissibleTime X A m then MvPolynomial.eval (z m) (G m) else 1)
      (untruncated T) := by
  let f := D.frame
  let b := fun m => if admissibleTime X A m then MvPolynomial.eval (z m) (G m) else (1:ℤ)
  have h (c) (hc : c < f.M) : agrees (fun n => b (f.M*n+c)) (untruncated T) := by
    by_cases good : D.frame.GoodAt c
    · have h1 (n : ℕ) : admissibleTime X A (f.M*n+c) :=
        (D.admissible_progression i c n).mpr good
      simp only [b,h1,ite_true]
      obtain ⟨p,l,_,_,⟨P⟩⟩ := LocalProjection.frame_coordinates f c
      exact (prime_bound f setup trunc reg).eval_class D.rank_pos hc P (D.robust c good P)
        z he G hd (fun n => squarefree_over K (G n) (hg n)) ((coeff_small_iff G hd).mp hx) T ht
    · have h1 (n : ℕ) : ¬admissibleTime X A (f.M*n+c) :=
        mt (D.admissible_progression i c n).mp good
      simp only [b,h1,ite_false]
      exact agrees_at_one T
  exact ⟨eventually_residues f.pos (fun c hc => (h c hc).1),
    sublinear_residues f.pos (fun c hc => (h c hc).2.1),
    sublinear_residues f.pos (fun c hc => (h c hc).2.2.1),
    sublinear_residues f.pos (fun c hc => (h c hc).2.2.2)⟩

theorem simple_primes (hX : 1 < X) (ha : IsAlgebraic ℚ X)
    (hA : ∀ j i, IsAlgebraic ℚ (A j i)) (i : independent A) :
    ∃ T₀ : Finset ℕ, ∀ T : Finset ℕ, T₀ ⊆ T →
      agrees (fun m => if admissibleTime X A m then MvPolynomial.eval (z m) (G m) else 1)
        (untruncated T) := by
  obtain ⟨K,_,_,⟨D⟩⟩ := exists_data hX ha hA
  obtain ⟨T₀,ht⟩ := exists_admissible D.frame
  refine ⟨T₀,fun T h => Data.simple_primes setup trunc reg z he G hd hg hx D i T ?_⟩
  exact Weighted.admissible_mono _ ht (above_mono h)

theorem Data.simple_full (D : Data X A K) (c : ℕ) (hc : c < D.frame.M)
    (hw : D.frame.W c = ⊤) :
    agrees (fun n => MvPolynomial.eval (z (D.frame.M*n+c)) (G (D.frame.M*n+c)))
      (fun b => Real.log |(b : ℝ)|) :=
  (prime_bound D.frame setup trunc reg).eval_class_full D.rank_pos hc hw z he G hd
    (fun n => squarefree_over K (G n) (hg n)) ((coeff_small_iff G hd).mp hx)

theorem simple_infinite (hX : 1 < X) (ha : IsAlgebraic ℚ X)
    (hA : ∀ j i, IsAlgebraic ℚ (A j i)) (i : independent A)
    (hi : Disc.InfiniteThreshold X) :
    agrees (fun m => MvPolynomial.eval (z m) (G m)) (fun b => Real.log |(b : ℝ)|) := by
  obtain ⟨K,_,_,⟨D⟩⟩ := exists_data hX ha hA
  apply moving_full D.frame setup trunc reg D.rank_pos z he G hd
    (fun n => squarefree_over K (G n) (hg n)) ((coeff_small_iff G hd).mp hx)
  intro c _
  refine D.infinite ?_ i c
  rintro ⟨n,hn⟩
  have he := Set.ext_iff.mp D.exceptional_set n
  obtain ⟨hp,hx'⟩ := he.mpr hn
  exact hi n hp hx'

end RPH.Coeff
