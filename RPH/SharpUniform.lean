module

public import RPH.SharpTrace
public import RPH.ExactHeight
public import RPH.MonicDegreeRoots
public import RPH.OrbitDivisibility
public import RPH.FactorLabels
public import RPH.FactorCenter

@[expose] public section


/-! Bounds in Section 7. The subset resolvent uses one specialization
of the integral closure for all the specified factors. -/
noncomputable section
open Polynomial Filter
namespace RPH
namespace Sharp
open Labels
variable {k : ℕ} {a : ℕ → Fin k → ℝ}

theorem monic_resolvents (k B D : ℕ) :
  ∃ D' : ℕ, 1 ≤ D' ∧ ∃ C : ℝ, 1 ≤ C ∧
    ∀ (z : Fin k → ℤ) (K : Type) [Field K] [NumberField K] (F : Family k K),
      Admissible B D F → F.Monic → (specialize F z).natDegree = F.natDegree → (specialize F z).Separable →
      ∃ e : RootSpace (generic F) ≃ RootSpace (specialize F z),
        specialImage e ⊆ genericImage (generic F) ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ (genericImage (generic F)).ncard →
          ∃ R : Family k K, Admissible B D' R ∧ R.Monic ∧
            polyHeight R ≤ C * (polyHeight F + 1) ∧ (specialize R z).Separable ∧ Detects e j R := by
  obtain ⟨D',hD',C,hC,hb⟩ := Symmetric.symmetric_bounds k B D
  refine ⟨D',hD',C,hC,?_⟩
  intro z K fld num F hf hmon hd hz
  obtain ⟨_,e,_,_,_,_,_,he⟩ := Ordering.monic_labels z hmon hf.2.2.2.2 hz
  have hn : F ≠ 0 := by
    intro h
    exact (Nat.ne_of_gt hf.2.1) (by rw [h,natDegree_zero])
  obtain ⟨t,s,ht,hs,hi,hi'⟩ := bounded_labels
    (scaled_inj (generic F) (genericScale_ne hn))
    ((scaled_inj (specialize F z) (specialScale_ne hn hf.2.1 hd)).comp e.injective)
  have hcard : Fintype.card (RootSpace (generic F)) = F.natDegree :=
    (card_rootSet_eq_natDegree hf.2.2.2.2 (IsAlgClosed.splits _)).trans (generic_degree F)
  rw [hcard] at ht hs
  refine ⟨e,he,?_⟩
  intro j hj hle
  obtain ⟨R,hD,hH,hg,he'⟩ := hb z K F hf hd hz e t s j ht hs hj hle
  have hm : R.Monic := by
    apply (IsFractionRing.injective (Params k K) (Functions k K)).monic_map_iff.mpr
    change (generic R).Monic
    rw [← monic_map_iff (f := algebraMap _ (AlgebraicClosure (Functions k K))),hg]
    exact resolvent_monic ..
  have hpos := positive_degree (scaled (generic F) (genericScale F)) t s hle
  rw [← hg,natDegree_map_eq_of_injective (algebraMap (Functions k K) (AlgebraicClosure (Functions k K))).injective,generic_degree] at hpos
  have hsep := Labels.separable hi j
  rw [← hg,separable_map] at hsep
  have hsep' := Labels.separable hi' j
  rw [← he',separable_map] at hsep'
  exact ⟨R,⟨hf.1,hpos,natDegree_le_totalDegree _,hD,hsep⟩,hm,hH,hsep',detects e hi hi' hg he'⟩

/-- Failure after regular specialization gives a monic resolvent with
a special root but no generic root over the given field. -/
theorem dropped (k B D : ℕ) :
    ∃ D' : ℕ, 1 ≤ D' ∧ ∃ C : ℝ, 1 ≤ C ∧
      ∀ (z : Fin k → ℤ) (K : Type) [Field K] [NumberField K] (F : Family k K),
        Admissible B D F → (specialize F z).natDegree = F.natDegree →
        (specialize F z).Separable → ¬ Preserved F z →
        ∃ R : Family k K, Admissible B D' R ∧ R.Monic ∧
          polyHeight R ≤ C * (polyHeight F + 1) ∧
          (∀ y, ¬ (generic R).IsRoot y) ∧ ∃ y, (specialize R z).IsRoot y := by
  obtain ⟨D',hd,C,hC,hres⟩ := monic_resolvents k B (D * D)
  obtain ⟨H,hH,hsize⟩ := Bounds.monic_height k D
  refine ⟨D',hd,C * (H+1),one_le_mul_of_one_le_of_one_le hC (by linarith),?_⟩
  intro z K fld num F hF hdeg hsep hfail
  obtain ⟨hm,hn,hD,hg,hs,_,_,_,_,_,_,back⟩ :=
    Ordering.monic_model hF.2.1 hF.2.2.2.1 hF.2.2.2.2 hdeg hsep
  let M := (normalized F).integralNormalization
  have hadeg := hF.2.2.1.trans hF.2.2.2.1
  have ha : Admissible B (D * D) M :=
    ⟨hF.1,hF.2.1.trans hn.ge,natDegree_le_totalDegree M,hD.trans (Nat.mul_le_mul_right D hadeg),hg⟩
  have hz : (specialize M z).natDegree = M.natDegree := hm.natDegree_map (MvPolynomial.eval (fun i => (z i : K)))
  obtain ⟨e,hi,hdet⟩ := hres z K M ha hm hz hs
  obtain ⟨R,hR,hr,hheight,_,hh⟩ := hdet (specialImage e).ncard
    ((Set.ncard_pos).mpr ⟨1,special_one e⟩) (Set.ncard_le_ncard hi)
  refine ⟨R,hR,hr,hheight.trans ?_,resolvent_of_drop_by_dvd e hi (mt back hfail) hh⟩
  have hne : F ≠ 0 := fun he => (Nat.ne_of_gt hF.2.1) (by rw [he,natDegree_zero])
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by
    unfold M
    linarith [hsize K F hne hF.2.2.2.1, polyHeight_nonneg F]) (by linarith)

theorem uniform (hreg : RegularSpecializationsAt a) (hroot : RootExclusionAt a) :
    UniformAt a := by
  intro B D hB hD
  obtain ⟨D',hD',C,hC,hdrop⟩ := dropped k B D
  obtain ⟨η,hη,hreg⟩ := hreg B D hB hD
  obtain ⟨δ,hδ,hroot⟩ := hroot B D' hB hD'
  have hc : 0 < C := by linarith
  let t := δ/2/C
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((hreg.and hroot).and (eventual_linear_bound C (half_pos hδ)))
  refine ⟨min η t, lt_min hη ht, max N 1, le_max_right _ _, ?_⟩
  intro m hm z K fld num F hf hcost
  obtain ⟨⟨hg,hn⟩, hlin⟩ := hN m ((le_max_left _ _).trans hm)
  obtain ⟨hdeg,hsep⟩ := hg z K F hf (hcost.trans (mul_le_mul_of_nonneg_right
    (min_le_left _ _) (Nat.cast_nonneg _)))
  by_contra hd
  obtain ⟨R,hR,hmR,hheight,hno,y,hy⟩ := hdrop z K F hf hdeg hsep hd
  apply hn z K R hR hmR hno _ y hy
  have hsmall := hcost.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
  have hu := mul_le_mul_of_nonneg_left hsmall hc.le
  rw [← mul_assoc, show C * t = δ/2 from mul_div_cancel₀ _ hc.ne'] at hu
  have h₁ := mul_le_mul_of_nonneg_right hC (logDisc_nonneg K)
  have h₂ := mul_le_mul_of_nonneg_right hC (logErrorAt_nonneg a m z)
  unfold costAt at *
  linarith

theorem of_test (h : IrreducibleRootsAt a) : UniformAt a :=
  let ex := Conjugate.by_volume (Factor.rational_rootsAt h)
  uniform (regular_of_nonzeroAt (Bounds.nonvanishingAt_exact ex)
    (fun B D _ _ => Bounds.resultant_bounds k B D)) ex

end Sharp

namespace Main
open Series ModelHeight VojtaUse

theorem by_exact_bounds (hp : BranchPurity) (hc : Splitting.Comparison)
    (hs : OAI.NumberTheory.Vojta.Setup) (hv : Truncated) (hr : LogForm.RegularFactorial)
    {k : ℕ} {K : Type} [Field K] [NumberField K] {a : ℕ → Fin k → ℝ}
    (f : LocalFrame a K) (hg : f.Good) : UniformAt a :=
  Sharp.uniform
    (regular_of_nonzeroAt (Factor.nonzeroAt f hg) (fun B D _ _ => Bounds.resultant_bounds k B D))
    (Conjugate.by_volume (Factor.rational_rootsAt
      (ParameterRational.irreducible_roots f (Specialization.fixed K) hg
        (RegularConstants.regular_after_power f)
        (liftAt f (Specialization.fixed K) (purity_of_branch hp _)
          (pole_bound_three_heights f hs hv hp hr)) (Splitting.etale_splits hc))))

end Main
end RPH
