module

public import RPH.CenterShift
public import RPH.CoverLattice

@[expose] public section


/-! Uniform specialization on a set of times excludes every fixed thin set
in an exponentially expanding window on that same set of times. -/
noncomputable section
open Polynomial Filter
namespace RPH
variable {k : ℕ} {K : Type} [Field K] {S : Set ℕ} {a : ℕ → Fin k → ℝ}

theorem UniformOn.fixed (h : UniformOn a S) [NumberField K]
    (F : Family k K) (hd : 1 ≤ F.natDegree) (hs : (generic F).Separable) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, m ∈ S →
      ∀ z : Fin k → ℤ, logErrorAt a m z ≤ c * m → Preserved F z := by
  obtain ⟨η,hη,N,_,hN⟩ := h (Module.finrank ℚ K + 1) (totalDegree F + 1)
    (by omega) (by omega)
  refine ⟨η/2,half_pos hη,?_⟩
  filter_upwards [eventually_ge_atTop N,eventual_linear_bound
    (polyHeight F + logDisc K) (half_pos hη)] with m hm ht
  intro hS z hz
  exact hN m hm hS z K F ⟨by omega,hd,natDegree_le_totalDegree F,by omega,hs⟩
    (by unfold costAt; linarith)

theorem UniformOn.exclusion (h : UniformOn a S)
    [NumberField K] {T : Set (Fin k → ℤ)} (ht : PolyThin K T) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, m ∈ S →
      ∀ z : Fin k → ℤ, logErrorAt a m z ≤ c * m → z ∉ T := by
  induction ht with
  | closed A ha =>
    let F : Family k K := C A * X
    have hd : F.natDegree = 1 := natDegree_C_mul_X A ha
    have hi : Irreducible (generic F) := by
      apply irreducible_of_degree_eq_one
      rw [degree_eq_natDegree (by intro he; have := generic_degree F
                                  rw [he, natDegree_zero, hd] at this; omega),
        generic_degree, hd]
      simp
    obtain ⟨c, hc, hN⟩ := h.fixed F hd.ge hi.separable
    refine ⟨c, hc, ?_⟩
    filter_upwards [hN] with m hm
    intro hS z hz hzero
    change MvPolynomial.eval (fun i => (z i : K)) A = 0 at hzero
    have hdeg := (hm hS z hz).1
    rw [hd] at hdeg
    simp [specialize, F, hzero] at hdeg
  | cover F hi hd =>
    obtain ⟨c, hc, hN⟩ := h.fixed F (by omega) hi.separable
    refine ⟨c, hc, ?_⟩
    filter_upwards [hN] with m hm
    rintro hS z hz ⟨y, hy⟩
    exact (hm hS z hz).no_root hi hd y hy
  | union _ _ hs ht =>
    obtain ⟨c, hc, h₁⟩ := hs
    obtain ⟨d, hd, h₂⟩ := ht
    refine ⟨min c d, lt_min hc hd, ?_⟩
    filter_upwards [h₁, h₂] with m h₁m h₂m
    intro hS z hz
    exact not_or.mpr ⟨h₁m hS z (hz.trans (mul_le_mul_of_nonneg_right
      (min_le_left _ _) (by positivity))), h₂m hS z (hz.trans (mul_le_mul_of_nonneg_right
      (min_le_right _ _) (by positivity)))⟩
  | subset _ hsub ih =>
    obtain ⟨c, hc, hN⟩ := ih
    refine ⟨c, hc, ?_⟩
    filter_upwards [hN] with m hm
    exact fun hS z hz hmem => hm hS z hz (hsub hmem)

theorem UniformOn.avoid (h : UniformOn a S)
    [NumberField K] {z : ℕ → Fin k → ℤ} (hz : BoundedRoundingAt a z)
    (T : Set (Fin k → K)) (ht : Covers.GeometricThin K T) :
    {m | m ∈ S ∧ Covers.coords K (z m) ∈ T}.Finite := by
  obtain ⟨c,hc,hN⟩ := h.exclusion (Covers.lattice ht)
  obtain ⟨C,hC⟩ := hz.logErrorAt_le
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hN.and (eventual_linear_bound C hc))
  refine (Set.finite_Iio N).subset ?_
  rintro m ⟨hm,hmem⟩
  exact lt_of_not_ge fun hge => (hN m hge).1 hm _ ((hC m).trans (hN m hge).2) hmem

theorem UniformAt.avoid (h : UniformAt a) {z : ℕ → Fin k → ℤ}
    (hz : BoundedRoundingAt a z) : Covers.AllUH z := by
  intro K _ _ T ht
  exact ((h.onSet Set.univ).avoid hz T ht).subset (fun _ he => ⟨trivial,he⟩)

end RPH
