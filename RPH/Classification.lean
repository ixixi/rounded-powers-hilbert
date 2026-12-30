module

public import RPH.Shift
public import RPH.Resolvent

@[expose] public section


/-! Arithmetic parts of necessity, tuple classification and threshold.
The geometric image and descent steps are explicit separate obligations. -/
noncomputable section
open scoped Classical
open Multiplicative
namespace RPH
variable {k d : ℕ} {K : Type} [Field K] [NumberField K]

def AllPolyUH (z : ℕ → Fin k → ℤ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], PolyUH L z

def ThinDescent (k : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (T : Set (Fin k → ℤ)), PolyThin L T → PolyThin ℚ T

theorem not_uh_of_finite_shifts {β : Type} {z : ℕ → Fin k → ℤ} {m : ℕ → ℕ}
    (hm : Function.Injective m) {b : ℕ → β} (hf : (Set.range b).Finite)
    (T : β → Set (Fin k → ℤ)) (ht : ∀ w, PolyThin ℚ (T w))
    (hmT : ∀ n, z (m n) ∈ T (b n)) : ¬ PolyUH ℚ z := by
  intro hu
  have hfin : (⋃ w ∈ Set.range b, {l | z l ∈ T w}).Finite :=
    hf.biUnion (fun w _ => hu _ (ht w))
  apply Set.infinite_range_of_injective hm
  apply hfin.subset
  rintro _ ⟨n,rfl⟩
  exact Set.mem_iUnion₂.mpr ⟨_,⟨n,rfl⟩,hmT n⟩

namespace Frame
variable {a : Fin k → ℝ} (f : Frame a K)

/-- Integral points in the translated image, allowing arbitrary values for
all the free affine coordinates. A torus point is a character of its lattice. -/
def imageSet (π : (Fin k → K) →ₗ[K] (Fin d → K)) (c N : ℕ) (b : Fin d → K) :
    Set (Fin k → ℤ) :=
  {x | ∃ t : Multiplicative (Fin f.s → ℤ) →* Kˣ,
    π (fun j => (x j : K)) =
      b + ∑ u ∈ f.support, ((t (ofAdd u) : K) ^ N) • f.projected π c u}

theorem progression_mem (π : (Fin k → K) →ₗ[K] (Fin d → K))
    (c N : ℕ) (z : ℕ → Fin k → ℤ) (n : ℕ) :
    z (f.M*(n*N)+c) ∈ f.imageSet π c N (f.shift π c z (n*N)) := by
  refine ⟨f.g ^ n, ?_⟩
  rw [shift]
  simp only [MonoidHom.pow_apply, Units.val_pow_eq_pow_val, ← pow_mul]
  exact (sub_add_cancel _ (f.projectedValue π c (n*N))).symm

/-- The normalization argument must give thinness over some number field
for the *whole* image, without excluding any exceptional parameter values. -/
def ImageThin : Prop :=
  ∀ c < f.M, ∀ (d : ℕ) (π : (Fin k → K) →ₗ[K] (Fin d → K)), Function.Surjective π →
    RationalProjection π → LinearMap.ker π = f.W c → ∀ N : ℕ, 1 ≤ N →
    ¬ RegularMap (f.pullback π c N) → ∀ b,
    ∃ (L : Type) (_ : Field L) (_ : NumberField L), PolyThin L (f.imageSet π c N b)

theorem necessary (him : f.ImageThin) (hd : ThinDescent k)
    {z : ℕ → Fin k → ℤ} (hz : BoundedRounding a z) (hu : PolyUH ℚ z) : f.Good := by
  intro c hc d π hπ hq hk N hN
  by_contra hbad
  have hthin (b) : PolyThin ℚ (f.imageSet π c N b) := by
    obtain ⟨L,_,_,h⟩ := him c hc d π hπ hq hk N hN hbad b
    exact hd L _ h
  have hfin : (Set.range (fun n => f.shift π c z (n*N))).Finite := by
    apply (f.finite_shifts π hk hz).subset
    rintro _ ⟨n,rfl⟩
    exact ⟨n*N,rfl⟩
  have hinj : Function.Injective (fun n => f.M*(n*N)+c) := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_right hN
      (Nat.eq_of_mul_eq_mul_left f.pos (Nat.add_right_cancel hij))
  exact not_uh_of_finite_shifts hinj hfin _ hthin (f.progression_mem π c N z) hu

theorem tuple_reduction (him : f.ImageThin) (hd : ThinDescent k)
    (hreg : f.Good → RegularSpecializations a)
    (hroot : f.Good → RootExclusion a)
    (hr : ∀ B D, 1 ≤ B → 1 ≤ D → ResolventConstruction k B D)
    {z : ℕ → Fin k → ℤ} (hz : BoundedRounding a z) :
    (f.Good ↔ PolyUH ℚ z) ∧ (PolyUH ℚ z ↔ Uniform a) ∧ (Uniform a → AllPolyUH z) := by
  have hg (h : f.Good) := uniform_from_resolvents (hreg h) (hroot h) hr
  have hu (h : Uniform a) : AllPolyUH z := fun L _ _ => h.avoid L hz
  have hn := f.necessary him hd hz
  exact ⟨⟨fun h => hu (hg h) ℚ, hn⟩,⟨hg ∘ hn, fun h => hu h ℚ⟩,hu⟩

theorem rounding_iff (him : f.ImageThin) (hd : ThinDescent k)
    (hreg : f.Good → RegularSpecializations a)
    (hroot : f.Good → RootExclusion a)
    (hr : ∀ B D, 1 ≤ B → 1 ≤ D → ResolventConstruction k B D)
    {z : ℕ → Fin k → ℤ} (hz : BoundedRounding a z) :
    PolyUH ℚ z ↔ PolyUH ℚ (floorSeq a) :=
  (f.tuple_reduction him hd hreg hroot hr hz).1.symm.trans
    (f.tuple_reduction him hd hreg hroot hr (boundedRounding_floor a)).1

end Frame
end RPH
