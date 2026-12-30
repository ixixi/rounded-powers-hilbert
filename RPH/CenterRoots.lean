module

public import RPH.IrreducibleRoots
public import RPH.Center

@[expose] public section


/-! Moving roots over variable number fields for an arbitrary sequence
of centres. The template, trace and small basis bounds are independent of
that sequence. -/
noncomputable section
open Polynomial Filter
open scoped Classical
namespace RPH
variable {k : ℕ} {a : ℕ → Fin k → ℝ}

def RegularSpecializationsAt (a : ℕ → Fin k → ℝ) : Prop :=
  ∀ B D : ℕ, 1 ≤ B → 1 ≤ D → ∃ η : ℝ, 0 < η ∧ ∀ᶠ m : ℕ in atTop,
    ∀ (z : Fin k → ℤ) (K : Type) [Field K] [NumberField K] (F : Family k K),
      Admissible B D F → costAt a m z F ≤ η*m →
      (specialize F z).natDegree = F.natDegree ∧ (specialize F z).Separable

/-- The monic moving root exclusion of Section 7.2. -/
def RootExclusionAt (a : ℕ → Fin k → ℝ) : Prop :=
  ∀ B D : ℕ, 1 ≤ B → 1 ≤ D → ∃ η : ℝ, 0 < η ∧ ∀ᶠ m : ℕ in atTop,
    ∀ (z : Fin k → ℤ) (K : Type) [Field K] [NumberField K] (R : Family k K),
      Admissible B D R → R.Monic → (∀ y, ¬(generic R).IsRoot y) →
      costAt a m z R ≤ η*m → ∀ y, ¬(specialize R z).IsRoot y


namespace Conjugate

def RationalRootsAt (a : ℕ → Fin k → ℝ) : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∃ η : ℝ, 0 < η ∧ ∀ᶠ m : ℕ in atTop,
    ∀ (z : Fin k → ℤ) (Q : Family k ℚ), 1 ≤ Q.natDegree →
      totalDegree Q ≤ D → Q.Monic → (generic Q).Separable →
      (∀ y, ¬ (generic Q).IsRoot y) → logErrorAt a m z + polyHeight Q ≤ η*m →
      ∀ y, ¬ (specialize Q z).IsRoot y

theorem root_exclusionAt {a : ℕ → Fin k → ℝ} (hq : RationalRootsAt a)
    (hb : ∀ B, 1 ≤ B → SmallBasis B)
    (hp : ∀ B D, 1 ≤ B → 1 ≤ D → ProductSize k B D) : RootExclusionAt a := by
  intro B D hB hD
  obtain ⟨A,hA,ha⟩ := hb B hB
  obtain ⟨H,hH,hc⟩ := curve_bound (k := k) B D
  obtain ⟨D',hD',C',hC,hs⟩ := hp B D hB hD
  obtain ⟨η,hη,hN⟩ := hq D' hD'
  have hA' : 0 < A := by linarith
  have hH' : 0 < H := by linarith
  have hC' : 0 < C' := by linarith
  let T : ℝ := C' * (H * A + 1)
  let U : ℝ := C' * (H * (A + B) + 1)
  have hT : 0 < T := by unfold T;positivity
  refine ⟨η/2/T,by positivity,?_⟩
  filter_upwards [hN,eventual_linear_bound U (half_pos hη)] with m hm hu
  intro z K fld num F hf hmon hn hcost y hy
  obtain ⟨b,hb'⟩ := ha K hf.1
  obtain ⟨t,ht,Q,hQ⟩ := trace_model hmon hn b
  obtain ⟨hd,hh⟩ := hs K F _ Q hf hmon hQ
  have hr := hQ.2.2.2.1 z y hy
  apply hm z Q (positive hQ.1 hr) hd hQ.1 hQ.2.1 hQ.2.2.1 _ _ hr
  have ht' := hc K F b t _ hf (mul_nonneg hA'.le (add_nonneg (logDisc_nonneg K)
    zero_le_one)) hb' ht
  have h₁ := mul_le_mul_of_nonneg_left hcost hT.le
  rw [← mul_assoc,mul_div_cancel₀ _ hT.ne'] at h₁
  have h₂ := mul_le_mul_of_nonneg_left ht' hC'.le
  have h₃ := mul_le_mul_of_nonneg_right hC (logErrorAt_nonneg a m z)
  have h₄ := mul_nonneg (mul_nonneg hC'.le (mul_nonneg hH'.le hA'.le))
    (add_nonneg (polyHeight_nonneg F) (logErrorAt_nonneg a m z))
  have h₅ := mul_nonneg hC'.le (logDisc_nonneg K)
  unfold T U costAt at *
  linarith

end Conjugate

open Conjugate

def IrreducibleRootsAt (a : ℕ → Fin k → ℝ) : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∃ η : ℝ, 0 < η ∧ ∀ᶠ m : ℕ in atTop,
    ∀ (z : Fin k → ℤ) (Q : Family k ℚ), 2 ≤ Q.natDegree →
      totalDegree Q ≤ D → Irreducible (generic Q) →
      logErrorAt a m z + polyHeight Q ≤ η*m → ∀ y, ¬ (specialize Q z).IsRoot y

theorem rational_of_irreducibleAt (h : IrreducibleRootsAt a) : RationalRootsAt a := by
  intro D hD
  obtain ⟨H,hH,hb⟩ := Factor.monic_height k D
  obtain ⟨η,hη,hN⟩ := h D hD
  have hp : 0 < H := by linarith
  refine ⟨η/2/H,by positivity,?_⟩
  filter_upwards [hN,eventual_linear_bound H (half_pos hη)] with m hm hlin
  intro z Q _ hd hq _ hn hc y hy
  obtain ⟨P,hp',hdiv,hi,hy'⟩ := Factor.irreducible_at_root hq hy
  apply hm z P (Factor.eligible hp' hdiv hn hy')
    ((Factor.dvd_degree hq.ne_zero hdiv).trans hd) hi _ y hy'
  have h₁ := mul_le_mul_of_nonneg_left hc hp.le
  rw [← mul_assoc,mul_div_cancel₀ _ hp.ne'] at h₁
  have h₂ := mul_le_mul_of_nonneg_right hH (logErrorAt_nonneg a m z)
  linarith [hb Q P hq hp' hdiv hd]

theorem irreducible_of_uniformAt (h : UniformAt a) : IrreducibleRootsAt a := by
  intro D hD
  obtain ⟨η,hη,N,_,hN⟩ := h 1 D le_rfl hD
  refine ⟨η/2,half_pos hη,?_⟩
  filter_upwards [eventually_ge_atTop N,eventual_linear_bound (logDisc ℚ) (half_pos hη)]
    with m hm hdisc
  intro z Q hd ht hi hc y hy
  obtain ⟨hdeg,_,hs⟩ := hN m hm z ℚ Q
    ⟨by simp,by omega,natDegree_le_totalDegree _,ht,hi.separable⟩ (by unfold costAt; linarith)
  have hn : specialize Q z ≠ 0 := by
    intro he
    rw [he,natDegree_zero] at hdeg
    omega
  obtain ⟨x,hx⟩ := hs.root_lifts hn y hy
  exact hi.not_isRoot_of_natDegree_ne_one (by rw [generic_degree]; omega) hx

end RPH
