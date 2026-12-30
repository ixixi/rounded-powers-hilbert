module

public import RPH.JointSingle
public import RPH.PointFraction

@[expose] public section


/-! The extension used for a single transposition.  The two copies of the
rational function field are related by the chosen coefficient substitution. -/
noncomputable section
open Polynomial RPH.Groups RPH.Constants IntermediateField
open scoped Classical
namespace RPH.Joint

variable {k d : ℕ}
local notation "D" => Functions k ℚ
local notation "R" => Params k ℚ

theorem finite_model (hd : d ≤ k) (hd' : 0 < d) (c b : Fin d → ℤ) (hc : ∀ i, c i ≠ 0) :
    ∃ j : D →+* D, j.comp (algebraMap R D) = (algebraMap R D).comp (model hd c b).toRingHom ∧
      FiniteDimensional j.fieldRange D ∧
      ∀ g : D →+* AlgebraicClosure D,
        g.comp (algebraMap R D) = (algebraMap R (AlgebraicClosure D)).comp (model hd c b).toRingHom →
        g = (algebraMap D (AlgebraicClosure D)).comp j := by
  let M := (model hd c b).toRingHom
  let j : D →+* D := IsFractionRing.lift (g := (algebraMap R D).comp M)
    ((IsFractionRing.injective R D).comp (model_injective hd hd' c b hc))
  have he : j.comp (algebraMap R D) = (algebraMap R D).comp M :=
    by apply RingHom.ext; intro a; rw [RingHom.comp_apply]; unfold j; rw [IsFractionRing.lift_algebraMap]
  have hj (a : R) : j (pol a) = pol (model hd c b a) := DFunLike.congr_fun he a
  refine ⟨j,he,?_,?_⟩
  · let B := j.fieldRange
    let v (i : Fin k) : D := pol (MvPolynomial.X i)
    have hi (i : Fin k) : IsIntegral B (v i) := by
      by_cases h : i.val < d
      · let p := (generic (factor hd c b)).map j.rangeRestrictField
        suffices h' : IsIntegral B (-v i) by simpa using h'.neg
        refine ⟨p,((factor_shape hd hd' c b).1.map _).map _,?_⟩
        rw [← eval_map]
        have hcomp : (algebraMap B D).comp j.rangeRestrictField = j := rfl
        have hsplit : (factor hd c b).map M = ∏ i : Fin d, (X + C (MvPolynomial.X (i.castLE hd))) :=
          (factor_model hd c b hc).trans (elem_prod hd)
        unfold p generic
        rw [Polynomial.map_map,hcomp,Polynomial.map_map,he,← Polynomial.map_map,hsplit,Polynomial.map_prod,
          eval_prod,Finset.prod_eq_zero_iff]
        refine ⟨⟨i.val,h⟩,Finset.mem_univ _,?_⟩
        simp only [Polynomial.map_add,map_X,map_C,eval_add,eval_X,eval_C]
        exact neg_add_cancel _
      have hm : v i ∈ B :=
        ⟨v i,(hj _).trans (congrArg pol (model_tail hd c b i (le_of_not_gt h)))⟩
      exact isIntegral_algebraMap (x := (⟨_,hm⟩ : B))
    let T := adjoin B (Set.range v)
    have : FiniteDimensional B T := IntermediateField.finiteDimensional_adjoin
      (by rintro _ ⟨i,rfl⟩; exact hi i)
    have htop (x : D) : x ∈ T.toSubfield := by
      refine Pointwise.variable_test (s := k) (algebraMap ℚ D) T.toSubfield (RingHom.id D) (fun a => by simp) ?_ ?_ x
      · intro a
        have h : algebraMap ℚ D a ∈ B :=
          ⟨algebraMap ℚ D a,by simp⟩
        exact T.algebraMap_mem (⟨_,h⟩ : B)
      exact fun i => subset_adjoin B (Set.range v) (Set.mem_range_self i)
    exact Module.Finite.of_surjective T.val.toLinearMap (fun x => ⟨⟨x,htop x⟩,rfl⟩)
  intro g hg
  apply IsFractionRing.ringHom_ext (A := R)
  intro a
  change g (pol a) = algebraMap D _ (j (pol a))
  rw [hj,show g (pol a) = algebraMap R _ (model hd c b a) from DFunLike.congr_fun hg a]
  exact IsScalarTower.algebraMap_apply R D (AlgebraicClosure D) _

end RPH.Joint
