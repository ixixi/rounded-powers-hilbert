module

public import RPH.RadicalExamples
public import RPH.ChartCriteria
public import RPH.FinitePrimeGroup

@[expose] public section


/-! Specialization of both quintics, with an independent verification
of all conclusions about the rounded geometric series on the finite interval. -/
noncomputable section
open Filter Polynomial RPH.Groups RPH.Radical RPH.ModelHeight RPH.VojtaUse RPH.Series
namespace RPH.ChartCriteria

theorem quintic_table {m : ℕ} (hl : 1 ≤ m) (hu : m ≤ 10000) :
    Quintic (rationalFamily (fun i : Fin 5 => ⌊((3:ℝ)/2)^((i.val+1)*m)⌋)) :=
  quintic (FinitePrimeGroup.all_rows hl hu).1

theorem transition (hp : BranchPurity) (hc : Splitting.Comparison)
    (hs : OAI.NumberTheory.Vojta.Setup) (hv : Truncated) (hb : BranchCharts RationalFrame.threeHalves.localFrame) :
    ∀ᶠ m : ℕ in atTop,
      let q := ((3:ℚ)/2)^m
      let p := geometric 5 q
      let v := fun i : Fin 5 => ⌊(q:ℝ)^(i.val+1)⌋
      let w := fun i : Fin 5 => ⌊(splitFive i:ℝ)*(q:ℝ)^(i.val+1)⌋
      IsSplittingField ℚ (IntermediateField.adjoin ℚ {sqrtMinusThree}) p ∧
      Module.finrank ℚ p.SplittingField = 2 ∧ Nonempty (p.Gal ≃* Multiplicative (ZMod 2)) ∧
      (∀ z : ℂ, aeval z p = 0 → z ∈ solvableByRad ℚ ℂ) ∧
      (∀ i : Fin 5, |(v i:ℝ) - (q:ℝ)^(i.val+1)| / (q:ℝ)^(i.val+1) <
        ((2:ℝ)/3)^((i.val+1)*m)) ∧
      Quintic (rationalFamily v) ∧ Quintic (rationalFamily w) ∧ DistinctRealRoots w :=
  Radical.transition (uniform hp hc hs hv _ RationalFrame.good hb)

end RPH.ChartCriteria
