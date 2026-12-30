module

public import RPH.TraceEstimate
public import RPH.Failure

@[expose] public section


/-! Reduced inputs for the threshold and tuple statements.  Arithmetic descent to the
rational root problem is now unconditional. -/
noncomputable section
open Filter
namespace RPH
open Conjugate
variable {k : ℕ} {K : Type} [Field K] [NumberField K] {a : Fin k → ℝ}

theorem uniform_from_rational (hr : RationalRoots a) :
    Uniform a :=
  uniform_iff_root_exclusion.mpr (Trace.reduction hr)

theorem rational_of_uniform (hu : Uniform a) : RationalRoots a := by
  intro D hD
  obtain ⟨η,hη,h⟩ := hu.root_exclusion 1 D le_rfl hD
  refine ⟨η/2,half_pos hη,?_⟩
  filter_upwards [h,eventual_linear_bound (logDisc ℚ) (half_pos hη)] with m hm hdisc
  intro z Q hdeg hd hmon hs hn hc
  apply hm z ℚ Q ⟨by simp,hdeg,natDegree_le_totalDegree _,hd,hs⟩ hmon hn
  unfold cost
  linarith

theorem uniform_iff_rational :
    Uniform a ↔ RationalRoots a := ⟨rational_of_uniform,fun hr => uniform_from_rational hr⟩

namespace Frame

theorem tuple_by_rational (f : Frame a K)
    (hr : f.Good → RationalRoots a)
    {z : ℕ → Fin k → ℤ} (hz : BoundedRounding a z) :
    (f.Good ↔ PolyUH ℚ z) ∧ (PolyUH ℚ z ↔ Uniform a) ∧ (Uniform a → AllPolyUH z) :=
  f.tuple_by_roots (Constants.image_thin f) (fun hg => Trace.reduction (hr hg)) hz

theorem rounding_by_rational (f : Frame a K)
    (hr : f.Good → RationalRoots a)
    {z : ℕ → Fin k → ℤ} (hz : BoundedRounding a z) :
    PolyUH ℚ z ↔ PolyUH ℚ (floorSeq a) :=
  (f.tuple_by_rational hr hz).1.symm.trans
    (f.tuple_by_rational hr (boundedRounding_floor a)).1

theorem threshold_by_rational {X : ℝ} (hX : 1 < X) (ha : IsAlgebraic ℚ X) (hk : 0 < k) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (f : Frame (consecutive X k) L)
      (x : L), f.incl x = X ∧
      (0 < Rank.collapse f.incl x → 2 * Rank.collapse f.incl x ∣ f.M) ∧
      ((IsIntegral ℤ x → 0 < Rank.collapse f.incl x →
        f.SmallFibres (Rank.collapse f.incl x) f.s) →
        (f.Good → RationalRoots (consecutive X k)) →
        ∀ z, BoundedRounding (consecutive X k) z →
          (BelowThreshold f.incl x k ↔ PolyUH ℚ z) ∧
          (PolyUH ℚ z ↔ Uniform (consecutive X k)) ∧
          (Uniform (consecutive X k) → AllPolyUH z)) := by
  obtain ⟨L,_,_,f,x,he,hd,h⟩ := threshold_by_roots hX ha hk
  exact ⟨L,inferInstance,inferInstance,f,x,he,hd,fun hf hr =>
    h hf (Constants.image_thin f) (fun hg => Trace.reduction (hr hg))⟩

theorem full_nonintegral (f : Frame a K) (ha : ∀ i, 1 < a i) (hinj : Function.Injective a)
    (hni : ∀ i, ¬ IsIntegral ℤ (a i)) (hr : f.Good → RationalRoots a) :
    Uniform a ∧ ∀ z, BoundedRounding a z → AllPolyUH z := by
  have h := uniform_from_rational (hr (f.good_nonintegral ha hinj hni))
  exact ⟨h,fun _ hz L _ _ => h.avoid L hz⟩

end Frame

theorem Groups.quintics_by_rational
    (h : RationalFrame.threeHalves.Good → RationalRoots (consecutive (3/2) 5)) :
    ∀ᶠ m : ℕ in atTop,
      Groups.SymmetricGroup (fun i : Fin 5 => ⌊((3:ℝ)/2)^((i.val+1)*m)⌋) ∧
      Groups.SymmetricGroup (fun i : Fin 5 => ⌊(Groups.splitFive i:ℝ)*((3:ℝ)/2)^((i.val+1)*m)⌋) :=
  Groups.quintics (uniform_from_rational (h RationalFrame.good))

end RPH
