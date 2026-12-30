module

public import RPH.Ordering
public import RPH.SymmetricEstimate
public import RPH.Nonvanishing
public import RPH.FrameChoice
public import RPH.Groups

@[expose] public section


/-! Equivalence between moving root exclusion and full preservation.
This does not assert moving root exclusion for any particular frame. -/
noncomputable section
open Polynomial Filter
open scoped Classical
namespace RPH
variable {k : ℕ} {a : Fin k → ℝ} {K L : Type} [Field K] [Field L]

theorem resolvent_construction (k B D : ℕ) : ResolventConstruction k B D :=
  Symmetric.construction (Ordering.ordering_comparison k) B D

theorem SameAction.root_lifts [CharZero K] {P : K[X]} {Q : L[X]}
    (h : SameAction P Q) (hn : Q ≠ 0) (y : L) (hy : Q.IsRoot y) :
    ∃ x : K, P.IsRoot x := by
  have hy' : algebraMap L (AlgebraicClosure L) y ∈ Q.rootSet (AlgebraicClosure L) := by
    refine mem_rootSet.mpr ⟨hn,?_⟩
    rw [aeval_def,eval₂_at_apply,show eval y Q = 0 from hy,map_zero]
  let b : RootSpace Q := ⟨_,hy'⟩
  obtain ⟨e,he,_⟩ := h
  let x := e.symm b
  have hx : e x = b := e.apply_symm_apply _
  have hfix (σ : Absolute K) : σ x.val = x.val := by
    obtain ⟨τ,hτ⟩ := he σ
    have h' : e (rootAction P σ x) = e x := by
      apply Subtype.ext
      rw [show (e (rootAction P σ x)).val = τ (e x).val from hτ x,hx]
      exact τ.commutes y
    exact congrArg Subtype.val (e.injective h')
  obtain ⟨w,hw⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr hfix
  have hr := (mem_rootSet.mp x.property).2
  rw [← hw,aeval_def,eval₂_at_apply] at hr
  exact ⟨w,(map_eq_zero_iff _ (algebraMap K (AlgebraicClosure K)).injective).mp hr⟩

theorem Uniform.root_exclusion (h : Uniform a) : RootExclusion a := by
  intro B D hB hD
  obtain ⟨η,hη,N,_,hN⟩ := h B D hB hD
  refine ⟨η,hη,?_⟩
  filter_upwards [eventually_ge_atTop N] with m hm
  intro z K fld num F hf hmon hn hc y hy
  obtain ⟨_,_,hs⟩ := hN m hm z K F hf hc
  obtain ⟨x,hx⟩ := hs.root_lifts (hmon.map _).ne_zero y hy
  exact hn x hx

theorem uniform_iff_root_exclusion : Uniform a ↔ RootExclusion a :=
  ⟨Uniform.root_exclusion, fun h => Symmetric.uniform (Bounds.nonvanishing h) h
    (Ordering.ordering_comparison k)⟩

namespace Frame

theorem tuple_by_roots [NumberField K] (f : Frame a K)
    (him : f.ImageThin) (hroot : f.Good → RootExclusion a)
    {z : ℕ → Fin k → ℤ} (hz : BoundedRounding a z) :
    (f.Good ↔ PolyUH ℚ z) ∧ (PolyUH ℚ z ↔ Uniform a) ∧ (Uniform a → AllPolyUH z) :=
  f.tuple_consequences him (fun hg => Bounds.regular (Bounds.nonvanishing (hroot hg)))
    hroot (fun B D _ _ => resolvent_construction k B D) hz

theorem threshold_by_roots {X : ℝ} (hX : 1 < X) (ha : IsAlgebraic ℚ X) (hk : 0 < k) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (f : Frame (consecutive X k) L)
      (x : L), f.incl x = X ∧
      (0 < Rank.collapse f.incl x → 2 * Rank.collapse f.incl x ∣ f.M) ∧
      ((IsIntegral ℤ x → 0 < Rank.collapse f.incl x →
        f.SmallFibres (Rank.collapse f.incl x) f.s) →
        f.ImageThin → (f.Good → RootExclusion (consecutive X k)) →
        ∀ z, BoundedRounding (consecutive X k) z →
          (BelowThreshold f.incl x k ↔ PolyUH ℚ z) ∧
          (PolyUH ℚ z ↔ Uniform (consecutive X k)) ∧
          (Uniform (consecutive X k) → AllPolyUH z)) := by
  obtain ⟨L,_,_,f,x,he,hd,h⟩ := threshold_consequences hX ha hk
  exact ⟨L,inferInstance,inferInstance,f,x,he,hd,fun hf him hroot =>
    h hf him (fun hg => Bounds.regular (Bounds.nonvanishing (hroot hg))) hroot
      (fun B D _ _ => resolvent_construction k B D)⟩

end Frame

theorem Groups.quintics_by_roots
    (h : RationalFrame.threeHalves.Good → RootExclusion (consecutive (3/2) 5)) :
    ∀ᶠ m : ℕ in atTop,
      Groups.SymmetricGroup (fun i : Fin 5 => ⌊((3:ℝ)/2)^((i.val+1)*m)⌋) ∧
      Groups.SymmetricGroup (fun i : Fin 5 => ⌊(Groups.splitFive i:ℝ)*((3:ℝ)/2)^((i.val+1)*m)⌋) :=
  Groups.quintics (uniform_iff_root_exclusion.mpr (h RationalFrame.good))

end RPH
