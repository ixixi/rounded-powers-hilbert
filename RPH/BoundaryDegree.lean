module

public import RPH.RegularIndex
public import RPH.GeometricConclusions

@[expose] public section


/-! The common-power degree obstruction, including the case of a
translate. Positive rank gives a nontrivial image even when n = 2. -/
noncomputable section
open IntermediateField RPH.Coordinate
namespace RPH.GeometricField
variable {s d n : ℕ}

theorem finite_point (Y : Fin d → F s)
    (h : AlgebraicIndependent ℂ Y) (hs : s ≤ d) :
    FiniteDimensional (adjoin ℂ (Set.range Y)) (F s) := by
  have htr : Algebra.trdeg ℂ (F s) ≤ Cardinal.mk (Fin d) := by
    rw [trdeg_functions,Cardinal.mk_fin]
    exact_mod_cast hs
  have ha := (h.isTranscendenceBasis_of_trdeg_le_of_finite htr).isAlgebraic_field
  let B := adjoin ℂ (Set.range Y)
  let T := adjoin B (Set.range (@coord s))
  have : FiniteDimensional B T :=
    IntermediateField.finiteDimensional_adjoin (fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic x (R := B)).isIntegral)
  have hs : Function.Surjective T.val.toLinearMap := by
    intro x
    have hx : x ∈ T.restrictScalars ℂ :=
      contains_all (T.restrictScalars ℂ) (fun i =>
        (show coord i ∈ T from subset_adjoin B (Set.range (@coord s)) (Set.mem_range_self i))) x
    exact ⟨⟨x,hx⟩,rfl⟩
  exact Module.Finite.of_surjective T.val.toLinearMap hs

theorem power_degree (Y : Fin d → F s) (b : Fin d → ℂ) (hn : 0 < n)
    (hs : s ≤ d) :
    let Z := fun i => algebraMap ℂ (F s) (b i) + upward hn (Y i)
    AlgebraicIndependent ℂ Z →
      FiniteDimensional (adjoin ℂ (Set.range Z)) (F s) ∧
      n^s ∣ Module.finrank (adjoin ℂ (Set.range Z)) (F s) ∧
      n^s ≤ Module.finrank (adjoin ℂ (Set.range Z)) (F s) := by
  intro Z h
  have := finite_point Z h hs
  have he : adjoin ℂ (Set.range Z) ≤ (upward hn (s := s)).fieldRange := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨algebraMap ℂ (F s) (b i) + Y i,by
      change upward hn (algebraMap ℂ (F s) (b i) + Y i) = _
      rw [map_add,AlgHom.commutes]⟩
  rw [← power_index _ hn]
  exact ⟨this,finrank_dvd_of_le_left he,finrank_le_of_le_left he⟩

end RPH.GeometricField

