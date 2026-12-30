module

public import RPH.FactorCenter

@[expose] public section


/-! The sequential statements for the three steps of Section 7.
The denominator in each height estimate is the time m j. -/
noncomputable section
open Polynomial Filter
namespace RPH
variable {k B D : ℕ} {a : ℕ → Fin k → ℝ} {K : Type} [Field K] [NumberField K]
  {m : ℕ → ℕ} {z : ℕ → Fin k → ℤ}

namespace Factor

theorem sublinear_budget {u : ℕ → ℝ} (hm : StrictMono m) (hu : Sublinear m u)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ j in atTop, u j ≤ η * m j := by
  filter_upwards [hm.tendsto_atTop.eventually (eventually_gt_atTop 0),
    Tendsto.eventually hu (gt_mem_nhds hη)] with j hj h
  exact ((div_lt_iff₀ (Nat.cast_pos.mpr hj)).mp h).le

/-- No bound on the field discriminants is needed for nonvanishing. -/
theorem moving_eventuallyAt (f : LocalFrame a K) (hg : f.Good)
    (hm : StrictMono m) (he : Sublinear m (fun j => logErrorAt a (m j) (z j)))
    {L : ℕ → Type} [∀ j, Field (L j)] [∀ j, NumberField (L j)]
    {A : ∀ j, Params k (L j)} (hb : ∀ j, Module.finrank ℚ (L j) ≤ B)
    (hd : ∀ j, (A j).totalDegree ≤ D) (hn : ∀ j, A j ≠ 0)
    (hh : Sublinear m (fun j => polyHeight (C (A j)))) :
    ∀ᶠ j in atTop, MvPolynomial.eval (fun i => (z j i : L j)) (A j) ≠ 0 := by
  obtain ⟨η,hη,hN⟩ := moving_boundAt
    (rational_nonzeroAt (Series.captures f (Specialization.fixed K) hg)) B D
  filter_upwards [hm.tendsto_atTop.eventually hN, sublinear_budget hm (he.add hh) hη]
    with j h hc
  exact h (z j) (L j) (A j) (hb j) (hd j) (hn j) hc

/-- Apply nonvanishing to the leading coefficient times the resultant.
The discriminant of the number field still plays no role. -/
theorem regular_eventuallyAt (f : LocalFrame a K) (hg : f.Good)
    (hm : StrictMono m) (he : Sublinear m (fun j => logErrorAt a (m j) (z j)))
    {L : ℕ → Type} [∀ j, Field (L j)] [∀ j, NumberField (L j)]
    {F : ∀ j, Family k (L j)} (hf : ∀ j, Admissible B D (F j))
    (hh : Sublinear m (fun j => polyHeight (F j))) :
    ∀ᶠ j in atTop, (specialize (F j) (z j)).natDegree = (F j).natDegree ∧
      (specialize (F j) (z j)).Separable := by
  obtain ⟨D',_,H,_,hcert⟩ := Bounds.resultant_bounds k B D
  have hc := moving_eventuallyAt f hg hm he (A := fun j => certificate (F j))
    (fun j => (hf j).1) (fun j => (hcert _ _ (hf j)).1)
    (fun j => certificate_ne _ (hf j).2.1 (hf j).2.2.2.2)
    (((hh.add (sublinear_const hm 1)).const_mul H).mono
      (fun _ => polyHeight_nonneg _) (fun j => (hcert _ _ (hf j)).2))
  filter_upwards [hc] with j h
  exact (certificate_test (F j) (MvPolynomial.eval (fun i => (z j i : L j))) (hf j).2.1).mp h

end Factor

namespace Main
open Series ModelHeight VojtaUse
variable (hp : BranchPurity) (hc : Splitting.Comparison)
  (hs : OAI.NumberTheory.Vojta.Setup) (hv : Truncated) (hr : LogForm.RegularFactorial)
include hp hc hs hv hr

theorem by_conjugates_irreducibleAt (f : LocalFrame a K) (hg : f.Good) :
    IrreducibleRootsAt a :=
  ParameterRational.irreducible_roots f (Specialization.fixed K) hg
    (RegularConstants.regular_after_power f)
    (liftAt f (Specialization.fixed K) (purity_of_branch hp _)
      (pole_bound_three_heights f hs hv hp hr)) (Splitting.etale_splits hc)

theorem rational_roots_eventuallyAt (f : LocalFrame a K) (hg : f.Good)
    (hm : StrictMono m) (he : Sublinear m (fun j => logErrorAt a (m j) (z j)))
    {Q : ℕ → Family k ℚ} (hd : ∀ j, 2 ≤ (Q j).natDegree)
    (ht : ∀ j, totalDegree (Q j) ≤ D) (hi : ∀ j, Irreducible (generic (Q j)))
    (hh : Sublinear m (fun j => polyHeight (Q j))) :
    ∀ᶠ j in atTop, ∀ y, ¬(specialize (Q j) (z j)).IsRoot y := by
  obtain ⟨η,hη,hN⟩ := by_conjugates_irreducibleAt hp hc hs hv hr f hg (D+1) (by omega)
  filter_upwards [hm.tendsto_atTop.eventually hN, Factor.sublinear_budget hm (he.add hh) hη]
    with j h hcost
  exact h (z j) (Q j) (hd j) ((ht j).trans (Nat.le_succ _)) (hi j) hcost

theorem moving_roots_eventuallyAt (f : LocalFrame a K) (hg : f.Good)
    (hm : StrictMono m) (he : Sublinear m (fun j => logErrorAt a (m j) (z j)))
    {L : ℕ → Type} [∀ j, Field (L j)] [∀ j, NumberField (L j)]
    {F : ∀ j, Family k (L j)} (hb : ∀ j, Module.finrank ℚ (L j) ≤ B)
    (hd : ∀ j, totalDegree (F j) ≤ D) (hmon : ∀ j, (F j).Monic)
    (hsep : ∀ j, (generic (F j)).Separable)
    (hn : ∀ j y, ¬(generic (F j)).IsRoot y)
    (hh : Sublinear m (fun j => polyHeight (F j)))
    (hdisc : Sublinear m (fun j => logDisc (L j))) :
    ∀ᶠ j in atTop, ∀ y, ¬(specialize (F j) (z j)).IsRoot y := by
  obtain ⟨η,hη,hN⟩ := Factor.root_exclusionAt (by_conjugates_irreducibleAt hp hc hs hv hr f hg)
    (B+1) (D+1) (by omega) (by omega)
  filter_upwards [hm.tendsto_atTop.eventually hN,
    Factor.sublinear_budget hm ((he.add hh).add hdisc) hη] with j h hcost
  intro y hy
  by_cases hpos : 1 ≤ (F j).natDegree
  · exact h (z j) (L j) (F j) ⟨(hb j).trans (Nat.le_succ _),hpos,natDegree_le_totalDegree _,
      (hd j).trans (Nat.le_succ _),hsep j⟩ (hmon j) (hn j) hcost y hy
  have hzero : (F j).natDegree = 0 := by omega
  have hconst := eq_C_of_natDegree_eq_zero hzero
  have hone : (F j).coeff 0 = 1 := by rw [← hzero]; exact hmon j
  rw [hone,map_one] at hconst
  simp [specialize,hconst,IsRoot] at hy

end Main
end RPH
