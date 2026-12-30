module

public import RPH.TraceModel

@[expose] public section


/-! Quantitative reduction. The arithmetic size assertions are kept
distinct from root exclusion over the rationals. -/
noncomputable section
open Polynomial Module Filter Height
open scoped Classical
namespace RPH.Conjugate
variable {k B D : ℕ} {K : Type} [Field K] [NumberField K]

def RationalRoots (a : Fin k → ℝ) : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∃ η : ℝ, 0 < η ∧ ∀ᶠ m : ℕ in atTop,
    ∀ (z : Fin k → ℤ) (Q : Family k ℚ), 1 ≤ Q.natDegree →
      totalDegree Q ≤ D → Q.Monic → (generic Q).Separable →
      (∀ y, ¬ (generic Q).IsRoot y) → logError a m z + polyHeight Q ≤ η*m →
      ∀ y, ¬ (specialize Q z).IsRoot y

def SmallBasis (B : ℕ) : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ B →
    ∃ b : Basis (Fin (finrank ℚ K)) ℚ K,
      ∀ i, logHeight₁ (b i) ≤ A * (logDisc K + 1)

def ProductSize (k B D : ℕ) : Prop :=
  ∃ D' : ℕ, 1 ≤ D' ∧ ∃ H : ℝ, 1 ≤ H ∧
    ∀ (K : Type) [Field K] [NumberField K] (F : Family k K) (c : K) (Q : Family k ℚ),
      Admissible B D F → F.Monic → Model F c Q →
        totalDegree Q ≤ D' ∧ polyHeight Q ≤ H * (polyHeight F + logHeight₁ c + 1)

theorem curve_bound (B D : ℕ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (K : Type) [Field K] [NumberField K]
      (F : Family k K) (b : Basis (Fin (finrank ℚ K)) ℚ K) (t : ℕ) (h : ℝ),
      Admissible B D F → 0 ≤ h → (∀ i, logHeight₁ (b i) ≤ h) →
      t ≤ Labels.bound (F.natDegree ^ finrank ℚ K) (finrank ℚ K) →
      logHeight₁ (curve b t) ≤ H * (h + B) := by
  let I := Σ r : Fin (B+1), Σ d : Fin (D+1), Fin (Labels.bound (d.val ^ r.val) r.val + 1)
  let p (i : I) : Bounds.ZPoly (Fin i.1.val) :=
    ∑ j : Fin i.1.val, MvPolynomial.X j * (i.2.2.val : Bounds.ZPoly (Fin i.1.val)) ^ j.val
  choose A hA h using fun i => Bounds.bound (p i)
  refine ⟨1 + ∑ i, A i,le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hA i),?_⟩
  intro K fld num F b t v hf hv hx ht
  let i : I := ⟨⟨_,Nat.lt_succ_of_le hf.1⟩,⟨_,Nat.lt_succ_of_le
    (hf.2.2.1.trans hf.2.2.2.1)⟩,⟨t,Nat.lt_succ_of_le ht⟩⟩
  have hu := h i K b v hv hx
  simp only [p,Bounds.ev,map_sum,map_mul,MvPolynomial.eval₂Hom_X',map_pow,map_natCast] at hu
  exact hu.trans (mul_le_mul ((Finset.single_le_sum (f := A) (fun j _ => hA j)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))
    (add_le_add_right (Nat.cast_le.mpr hf.1) _) (by positivity) (by
      exact add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => hA j)))

theorem positive {Q : Family k ℚ} (hm : Q.Monic) {z : Fin k → ℤ} {y : ℚ}
    (hy : (specialize Q z).IsRoot y) : 1 ≤ Q.natDegree := by
  by_contra h
  have hd : Q.natDegree = 0 := by omega
  have he := eq_C_of_natDegree_eq_zero hd
  have hc : Q.coeff 0 = 1 := by rw [← hd];exact hm
  rw [hc,map_one] at he
  simp [specialize,he,IsRoot] at hy

theorem root_exclusion {a : Fin k → ℝ} (hq : RationalRoots a)
    (hb : ∀ B, 1 ≤ B → SmallBasis B)
    (hp : ∀ B D, 1 ≤ B → 1 ≤ D → ProductSize k B D) : RootExclusion a := by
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
  have h₃ := mul_le_mul_of_nonneg_right hC (logError_nonneg a m z)
  have h₄ := mul_nonneg (mul_nonneg hC'.le (mul_nonneg hH'.le hA'.le))
    (add_nonneg (polyHeight_nonneg F) (logError_nonneg a m z))
  have h₅ := mul_nonneg hC'.le (logDisc_nonneg K)
  unfold T U cost at *
  linarith

end RPH.Conjugate
