module

public import RPH.LocalPower
public import RPH.PowerRegularity
public import RPH.RootArithmetic
public import RPH.ClosedFibres
public import RPH.Groups

@[expose] public section


/-! The specialization and classification implications from the geometric
and Diophantine inputs, without a rational-root hypothesis. -/
noncomputable section
open RPH.Moving RPH.Series
namespace RPH.Series
variable {k : ℕ} {a : Fin k → ℝ} {K : Type} [Field K] [NumberField K]

abbrev LiftEtale (f : Frame a K) := LiftEtaleAt f.localFrame

theorem power_roots (f : Frame a K) (st : FixedST K) (hg : f.Good)
    (et : LiftEtale f) (sp : EtaleSplits f.s) : IrreducibleRoots a :=
  irreducible_roots f.localFrame st (f.localFrame_good.mpr hg)
    (RegularConstants.regular_after_power f.localFrame) et sp

end RPH.Series

namespace RPH.LocalFrame
variable {k : ℕ} {a : ℕ → Fin k → ℝ} {K : Type} [Field K] [NumberField K]

theorem uniform_of_covers (f : LocalFrame a K) (st : FixedST K) (hg : f.Good)
    (et : LiftEtaleAt f) (sp : EtaleSplits f.s) : UniformAt a :=
  uniform_iff_irreducibleAt.mpr
    (irreducible_roots f st hg (RegularConstants.regular_after_power f) et sp)

end RPH.LocalFrame

namespace RPH.Frame
variable {k : ℕ} {a : Fin k → ℝ} {K : Type} [Field K] [NumberField K]

theorem uniform_of_covers (f : Frame a K) (st : FixedST K) (hg : f.Good)
    (et : LiftEtale f) (sp : EtaleSplits f.s) : Uniform a :=
  uniform_iff_irreducible.mpr
    (power_roots f st hg et sp)

theorem tuple_of_covers (f : Frame a K) (st : FixedST K)
    (et : LiftEtale f) (sp : EtaleSplits f.s)
    {z : ℕ → Fin k → ℤ} (hz : BoundedRounding a z) :
    (f.Good ↔ PolyUH ℚ z) ∧ (PolyUH ℚ z ↔ Uniform a) ∧ (Uniform a → AllPolyUH z) :=
  f.tuple_by_irreducible
    (fun hg => power_roots f st hg et sp) hz

theorem threshold_of_covers (tests : ClosedFibres.Remaining) {X : ℝ} (hX : 1 < X) (ha : IsAlgebraic ℚ X) (hk : 0 < k) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (f : Frame (consecutive X k) L)
      (x : L), f.incl x = X ∧
      (0 < Rank.collapse f.incl x → 2 * Rank.collapse f.incl x ∣ f.M) ∧
      (FixedST L → LiftEtale f → EtaleSplits f.s →
        ∀ z, BoundedRounding (consecutive X k) z →
          (BelowThreshold f.incl x k ↔ PolyUH ℚ z) ∧
          (PolyUH ℚ z ↔ Uniform (consecutive X k)) ∧
          (Uniform (consecutive X k) → AllPolyUH z)) := by
  obtain ⟨L,_,_,f,x,he,hd,h⟩ := ClosedFibres.threshold tests hX ha hk
  exact ⟨L,inferInstance,inferInstance,f,x,he,hd,fun st et sp => h
    (fun hg => power_roots f st hg et sp)⟩

theorem full_of_covers (f : Frame a K) (st : FixedST K)
    (et : LiftEtale f) (sp : EtaleSplits f.s) (ha : ∀ i, 1 < a i) (hinj : Function.Injective a)
    (hni : ∀ i, ¬ IsIntegral ℤ (a i)) :
    Uniform a ∧ ∀ z, BoundedRounding a z → AllPolyUH z := by
  have h := f.uniform_of_covers st (f.good_nonintegral ha hinj hni) et sp
  exact ⟨h,fun _ hz => (f.tuple_of_covers st et sp hz).2.2 h⟩

end RPH.Frame

namespace RPH.Groups
open Filter

theorem quintics_of_covers (st : FixedST ℚ) (et : LiftEtale RationalFrame.threeHalves)
    (sp : EtaleSplits RationalFrame.threeHalves.s) :
    ∀ᶠ m : ℕ in atTop,
      SymmetricGroup (fun i : Fin 5 => ⌊((3:ℝ)/2)^((i.val+1)*m)⌋) ∧
      SymmetricGroup (fun i : Fin 5 => ⌊(splitFive i:ℝ)*((3:ℝ)/2)^((i.val+1)*m)⌋) :=
  quintics (RationalFrame.threeHalves.uniform_of_covers st RationalFrame.good et sp)

end RPH.Groups
