module

public import RPH.Construction
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

@[expose] public section


/-! A single homogeneous certificate guards degree and separability. -/
noncomputable section
open Polynomial Filter
namespace RPH
variable {k : ℕ} {K L : Type} [Field K] [Field L]

def certificate (F : Family k K) : Params k K :=
  F.leadingCoeff * resultant F F.derivative F.natDegree (F.natDegree - 1)

theorem resultant_at [CharZero L] (F : Family k K) (φ : Params k K →+* L)
    (hd : (F.map φ).natDegree = F.natDegree) :
    φ (resultant F F.derivative F.natDegree (F.natDegree - 1)) =
      resultant (F.map φ) (F.map φ).derivative := by
  rw [← resultant_map_map,natDegree_derivative,derivative_map,hd]

theorem certificate_test [CharZero L] (F : Family k K) (φ : Params k K →+* L)
    (hp : 1 ≤ F.natDegree) :
    φ (certificate F) ≠ 0 ↔ (F.map φ).natDegree = F.natDegree ∧ (F.map φ).Separable := by
  rw [certificate,map_mul,mul_ne_zero_iff, ← (show
      (F.map φ).natDegree = F.natDegree ↔ φ F.leadingCoeff ≠ 0 from
        natDegree_map_eq_iff.trans (or_iff_left (Nat.ne_of_gt hp)))]
  apply and_congr_right
  intro hd
  have hn : F.map φ ≠ 0 := by
    intro h
    exact (Nat.ne_of_gt hp) (by rw [← hd,h,natDegree_zero])
  rw [resultant_at _ _ hd,ne_eq,resultant_eq_zero_iff,separable_def]
  simp [hn]

theorem certificate_ne [CharZero K] (F : Family k K)
    (hp : 1 ≤ F.natDegree) (hs : (generic F).Separable) : certificate F ≠ 0 := by
  intro h
  exact (certificate_test F (algebraMap _ (Functions k K)) hp).mpr
    ⟨generic_degree F,hs⟩ (by rw [h,map_zero])

def MovingNonzero (a : Fin k → ℝ) : Prop :=
  ∀ B D : ℕ, 1 ≤ B → 1 ≤ D → ∃ η : ℝ, 0 < η ∧ ∀ᶠ m : ℕ in atTop,
    ∀ (z : Fin k → ℤ) (K : Type) [Field K] [NumberField K] (A : Params k K),
      Module.finrank ℚ K ≤ B → A.totalDegree ≤ D → A ≠ 0 →
      cost a m z (C A) ≤ η*m → MvPolynomial.eval (fun i => (z i : K)) A ≠ 0

def ResultantBounds (k B D : ℕ) : Prop :=
  ∃ D' : ℕ, 1 ≤ D' ∧ ∃ H : ℝ, 1 ≤ H ∧
    ∀ (K : Type) [Field K] [NumberField K] (F : Family k K), Admissible B D F →
      (certificate F).totalDegree ≤ D' ∧
      polyHeight (C (certificate F)) ≤ H * (polyHeight F + 1)

theorem regular_of_nonzero {a : Fin k → ℝ} (hn : MovingNonzero a)
    (hb : ∀ B D, 1 ≤ B → 1 ≤ D → ResultantBounds k B D) : RegularSpecializations a := by
  intro B D hB hD
  obtain ⟨D', hD', H, hH, hcert⟩ := hb B D hB hD
  obtain ⟨η,hη,hN⟩ := hn B D' hB hD'
  have hH' : 0 < H := by linarith
  refine ⟨η/2/H,by positivity,?_⟩
  filter_upwards [hN,eventual_linear_bound H (half_pos hη)] with m hm hlarge
  intro z K fld num F hf hc
  obtain ⟨hdegree,hheight⟩ := hcert K F hf
  apply (certificate_test F (MvPolynomial.eval (fun i => (z i : K))) hf.2.1).mp
  apply hm z K _ hf.1 hdegree (certificate_ne F hf.2.1 hf.2.2.2.2)
  have hu := mul_le_mul_of_nonneg_left hc hH'.le
  rw [← mul_assoc, mul_div_cancel₀ _ hH'.ne'] at hu
  have h₁ := mul_le_mul_of_nonneg_right hH (logDisc_nonneg K)
  have h₂ := mul_le_mul_of_nonneg_right hH (logError_nonneg a m z)
  unfold cost at *
  linarith

theorem uniform_reduction {a : Fin k → ℝ} (hn : MovingNonzero a)
    (hb : ∀ B D, 1 ≤ B → 1 ≤ D → ResultantBounds k B D)
    (hroot : RootExclusion a) (hspec : OrderingComparison k)
    (hr : ∀ B D, 1 ≤ B → 1 ≤ D → SymmetricBounds k B D) :
    Uniform a :=
  uniform_from_products (regular_of_nonzero hn hb) hroot hspec hr

end RPH
