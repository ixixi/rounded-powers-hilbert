module

public import RPH.GapHalfEval
public import RPH.SimplePrimeGapArch

@[expose] public section


/-! The two cases outside the first exceptional progression. -/
noncomputable section
open Filter RPH.Projection RPH.Applications RPH.Survivors
open scoped Classical
namespace RPH.SimplePrime.Gap

variable {K : Type} [Field K] [NumberField K] {X : ℝ} {c p l : ℕ}
    (f : Frame (consecutive X 2) K) (H : PrimeBound f.localFrame)
    (hx : 1 < X) (hpos : 0 < f.s) (hc : c < f.M)

include hx hpos hc in
theorem residue_arch (P : Split (f.localFrame.W c) p l) (i : Fin l) (hi : P.pick i = 0)
    (he : let b n := gap X (f.M*n+c)
          (∀ᶠ n in atTop, b n ≠ 0) ∧
          Sublinear id (fun n => logR1 (b n) - Real.log |(b n:ℝ)|) ∧
          Sublinear id (fun n => logsf (b n) - Real.log |(b n:ℝ)|) ∧
          Sublinear id (fun n => lograd (b n) - Real.log |(b n:ℝ)|)) :
    let b n := gap X (f.M*n+c)
    (∀ᶠ n in atTop, b n ≠ 0) ∧
    Sublinear id (fun n => logR1 (b n) - ((f.M*n+c:ℕ):ℝ)*Real.log X) ∧
    Sublinear id (fun n => logsf (b n) - ((f.M*n+c:ℕ):ℝ)*Real.log X) ∧
    Sublinear id (fun n => lograd (b n) - ((f.M*n+c:ℕ):ℝ)*Real.log X) := by
  obtain ⟨hne,h₁,hs,hr⟩ := he
  have ha := gap_arch hx f hpos hc P i hi hne
  exact ⟨hne,by simpa only [sub_add_sub_cancel] using h₁.add ha,
    by simpa only [sub_add_sub_cancel] using hs.add ha,
    by simpa only [sub_add_sub_cancel] using hr.add ha⟩

theorem floor_error (a : Fin 2 → ℝ) :
    Sublinear id (fun m => logErrorAt (fun n i => a i ^ n) m (floorSeq a m)) := by
  change Sublinear id (fun m => logError a m (floorSeq a m))
  simp only [Sublinear,logError_floor,zero_div]
  exact tendsto_const_nhds

include H hx hpos hc in
theorem residue_full (hw : f.localFrame.W c = ⊤) :
    let b n := gap X (f.M*n+c)
    (∀ᶠ n in atTop, b n ≠ 0) ∧
    Sublinear id (fun n => logR1 (b n) - ((f.M*n+c:ℕ):ℝ)*Real.log X) ∧
    Sublinear id (fun n => logsf (b n) - ((f.M*n+c:ℕ):ℝ)*Real.log X) ∧
    Sublinear id (fun n => lograd (b n) - ((f.M*n+c:ℕ):ℝ)*Real.log X) := by
  apply residue_arch f hx hpos hc (fullSplit hw) 0 rfl
  have h := H.fixed_residue hpos hc hw (floor_error (consecutive X 2)) gapPoly (gapPoly_squarefree K)
  simp only [gapPoly_eval] at h
  exact h

include H hx hpos hc in
theorem residue_half (P : Split (f.localFrame.W c) 1 1)
    (hP : P.π = pick 2 (by decide : 0 < 2)) (hi : P.pick 0 = 0)
    (hr : RowsRobust f.localFrame P) :
    let b n := gap X (f.M*n+c)
    (∀ᶠ n in atTop, b n ≠ 0) ∧
    Sublinear id (fun n => logR1 (b n) - ((f.M*n+c:ℕ):ℝ)*Real.log X) ∧
    Sublinear id (fun n => logsf (b n) - ((f.M*n+c:ℕ):ℝ)*Real.log X) ∧
    Sublinear id (fun n => lograd (b n) - ((f.M*n+c:ℕ):ℝ)*Real.log X) := by
  apply residue_arch f hx hpos hc P 0 hi
  have h := half_eval f.localFrame P (floorSeq (consecutive X 2)) H hpos hc hP hi hr
    (boundedRounding_floor _) (floor_error (consecutive X 2))
  simp only [gapPoly_eval] at h
  exact h

end RPH.SimplePrime.Gap
