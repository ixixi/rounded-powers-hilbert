module

public import RPH.MonicFactor
public import RPH.SmallPower

@[expose] public section


/-! Reduction to the irreducible rational problem, including families whose
leading term depends on the parameters. The implication from the fibre
criterion to the rational problem is still needed. -/
noncomputable section
open Polynomial Filter
namespace RPH
open Conjugate
variable {k : ℕ} {K : Type} [Field K] [NumberField K] {a : Fin k → ℝ}

def IrreducibleRoots (a : Fin k → ℝ) : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∃ η : ℝ, 0 < η ∧ ∀ᶠ m : ℕ in atTop,
    ∀ (z : Fin k → ℤ) (Q : Family k ℚ), 2 ≤ Q.natDegree →
      totalDegree Q ≤ D → Irreducible (generic Q) →
      logError a m z + polyHeight Q ≤ η*m → ∀ y, ¬ (specialize Q z).IsRoot y

theorem rational_of_irreducible (h : IrreducibleRoots a) : RationalRoots a := by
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
  have h₂ := mul_le_mul_of_nonneg_right hH (logError_nonneg a m z)
  linarith [hb Q P hq hp' hdiv hd]

theorem irreducible_of_uniform (h : Uniform a) : IrreducibleRoots a := by
  intro D hD
  obtain ⟨η,hη,N,_,hN⟩ := h 1 D le_rfl hD
  refine ⟨η/2,half_pos hη,?_⟩
  filter_upwards [eventually_ge_atTop N,eventual_linear_bound (logDisc ℚ) (half_pos hη)]
    with m hm hdisc
  intro z Q hd ht hi hc y hy
  obtain ⟨hdeg,_,hs⟩ := hN m hm z ℚ Q
    ⟨by simp,by omega,natDegree_le_totalDegree _,ht,hi.separable⟩ (by unfold cost; linarith)
  have hn : specialize Q z ≠ 0 := by
    intro he
    rw [he,natDegree_zero] at hdeg
    omega
  obtain ⟨x,hx⟩ := hs.root_lifts hn y hy
  exact hi.not_isRoot_of_natDegree_ne_one (by rw [generic_degree]; omega) hx

theorem uniform_iff_irreducible : Uniform a ↔ IrreducibleRoots a :=
  ⟨irreducible_of_uniform,fun h => uniform_from_rational (rational_of_irreducible h)⟩

theorem Frame.tuple_by_irreducible (f : Frame a K)
    (hr : f.Good → IrreducibleRoots a)
    {z : ℕ → Fin k → ℤ} (hz : BoundedRounding a z) :
    (f.Good ↔ PolyUH ℚ z) ∧ (PolyUH ℚ z ↔ Uniform a) ∧ (Uniform a → AllPolyUH z) :=
  f.tuple_by_rational (fun hg => rational_of_irreducible (hr hg)) hz

theorem Frame.threshold_by_irreducible {X : ℝ} (hX : 1 < X) (ha : IsAlgebraic ℚ X) (hk : 0 < k) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (f : Frame (consecutive X k) L)
      (x : L), f.incl x = X ∧
      (0 < Rank.collapse f.incl x → 2 * Rank.collapse f.incl x ∣ f.M) ∧
      ((IsIntegral ℤ x → 0 < Rank.collapse f.incl x →
        SmallPower.PowerRegular f.incl (x^Rank.collapse f.incl x)) →
        (f.Good → IrreducibleRoots (consecutive X k)) →
        ∀ z, BoundedRounding (consecutive X k) z →
          (BelowThreshold f.incl x k ↔ PolyUH ℚ z) ∧
          (PolyUH ℚ z ↔ Uniform (consecutive X k)) ∧
          (Uniform (consecutive X k) → AllPolyUH z)) := by
  obtain ⟨L,_,_,f,x,he,hd,h⟩ := SmallPower.threshold hX ha hk
  exact ⟨L,inferInstance,inferInstance,f,x,he,hd,fun hf hr =>
    h hf (fun hg => rational_of_irreducible (hr hg))⟩

end RPH
