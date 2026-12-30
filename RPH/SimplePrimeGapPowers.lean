module

public import RPH.SimplePrimeGapRates
public import RPH.GapTotal

@[expose] public section


/-! Three prime sums at every power of a Pisot or Salem base.
The chosen lift is arbitrary in any Galois number field. -/
noncomputable section
open NumberField Filter RPH.Applications RPH.VojtaUse
open scoped Classical Topology
namespace RPH.SimplePrime.Gap

variable {K : Type} [Field K] [NumberField K] {β : ℝ} {x : K}

theorem power_frame (hs : OAI.NumberTheory.Vojta.Setup) (hv : Truncated)
    (hr : LogForm.RegularFactorial)
    (f : Frame (consecutive β 2) K) (he : f.incl x = (β : ℂ))
    (ht : Main.Pisot β ∨ Main.Salem β) (hrank : 2 < Main.threshold_rank β) :
    Formula f.incl x β := by
  let _ := f.galois
  obtain ⟨w,hw,_⟩ := characters f he
  apply from_rates f he ht hrank
  intro c hc i m hm h
  obtain ⟨S,hS,_,hlim⟩ := slice_total f he ht hrank hs hv hr hw hc hm h
  have hq := total_eq f.localFrame (zeroSplit (W_bot f he ht c)) he ht hrank hw
    i.1 i.2 (offsets_pisot f he hm h) S hS
  dsimp only at hlim
  rw [hq] at hlim
  exact hlim

theorem powers (hs : OAI.NumberTheory.Vojta.Setup) (hv : Truncated)
    (hr : LogForm.RegularFactorial) [IsGalois ℚ K]
    (s : K →ₐ[ℚ] ℂ) (he : s x = (β : ℂ))
    (ht : Main.Pisot β ∨ Main.Salem β) (hrank : 2 < Main.threshold_rank β) :
    Formula s x β := by
  obtain ⟨f,hf,_,_⟩ := Frame.exists_with_lift s (consecutive β 2)
    (fun i => x ^ (i.val+1)) (fun i => by simp [he,consecutive])
    (fun _ => pow_ne_zero _ (lifted_ne he ht)) (by decide : 0 < 1)
  rw [← hf] at he ⊢
  exact power_frame hs hv hr f he ht hrank

end RPH.SimplePrime.Gap
