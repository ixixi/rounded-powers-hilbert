module

public import RPH.SimplePrimeGoal

@[expose] public section


/-! Recover the three arithmetic limits using exact local slopes. -/
noncomputable section
open NumberField Filter RPH.Projection RPH.Moving RPH.Parameters RPH.GenericGerms
open RPH.GenericLaurent RPH.GenericTranslation RPH.GenericObservations RPH.Series
open RPH.GenericIndependence RPH.Laurent RPH.Box RPH.Weighted
open scoped Classical
namespace RPH.SimplePrime

variable {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {K : Type} [Field K] [NumberField K]
    {f : LocalFrame a K} (H : PrimeBound f) (hpos : 0 < f.s) (hc : c < f.M)
    (P : Split (f.W c) p l) (z : ℕ → Fin k → ℤ) {m : ℕ → ℕ} (hm : StrictMono m)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))))
    {E : Type} [Field E] [Countable E] [Algebra K E]
    (φ : E →+* Sequences K) (hgen : FiniteParameters (algebraMap K E))
    (hφ : ∀ x, φ (algebraMap K E x) = emit K (fun _ => x)) (hs : SmallMap m φ)
    (G : RingOf E f.s l) (hG : G ≠ 0) (hSq : Squarefree G)
    (b : ℕ → ℤ) (hb : emit K (fun n => (b n : K)) = observe f φ P z m G)

include H hpos hc hm he hgen hφ hs hG hSq hb in
theorem PrimeBound.eval_all
    (ht : ∀ S : Finset (FinitePlace K), ∀ v : ↥S,
      theta f P (S := S) (.inr v) G = 0) :
    (∀ᶠ n in atTop, b n ≠ 0) ∧
    Sublinear m (fun n => logR1 (b n) - Real.log |(b n : ℝ)|) ∧
    Sublinear m (fun n => logsf (b n) - Real.log |(b n : ℝ)|) ∧
    Sublinear m (fun n => lograd (b n) - Real.log |(b n : ℝ)|) := by
  obtain ⟨S,_,had,hne,hu⟩ := H c hc p l P z m hm he E (algebraMap K E) φ hgen hφ hs
    G hG hSq b hb ∅
  refine ⟨hne,convert_all hm b hne S (fun v => ?_) hu⟩
  have h := (local_growth f P φ z hφ hm he hs hpos had (.inr v) G hG _ hb).2
  rw [ht] at h
  exact h

include H hpos hc hm he hgen hφ hs hG hSq hb in
theorem PrimeBound.eval_away (T : Finset ℕ)
    (ht : ∀ S : Finset (FinitePlace K), ∀ v : ↥S, v.val ∉ above K T →
      theta f P (S := S) (.inr v) G = 0) :
    (∀ᶠ n in atTop, b n ≠ 0) ∧
    Sublinear m (fun n => logR1 (b n) - untruncated T (b n)) ∧
    Sublinear m (fun n => logsf (b n) - untruncated T (b n)) ∧
    Sublinear m (fun n => lograd (b n) - untruncated T (b n)) := by
  obtain ⟨S,hS,had,hne,hu⟩ := H c hc p l P z m hm he E (algebraMap K E) φ hgen hφ hs
    G hG hSq b hb (above K T)
  refine ⟨hne,convert_away hm b hne T S hS (fun v hv => ?_) hu⟩
  have h := (local_growth f P φ z hφ hm he hs hpos had (.inr v) G hG _ hb).2
  rw [ht S v hv] at h
  exact h

omit [Countable E] in
theorem theta_off (T : Finset ℕ) (ht : Weighted.Admissible f (above K T))
    (S : Finset (FinitePlace K)) (v : ↥S) (hv : v.val ∉ above K T) :
    theta f P (S := S) (.inr v) G = 0 := by
  by_cases h : G = 0
  · simp [theta,h]
  obtain ⟨i,_,heq⟩ := theta_leads f P h (S := S) (.inr v)
  rw [heq]
  change 1 * Real.log (v.val.val (f.value (ofLex (ofLex i).1))) / (Module.finrank ℚ K : ℝ) = 0
  rw [ht _ hv,Real.log_one,mul_zero,zero_div]

end RPH.SimplePrime
