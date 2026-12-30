module

public import RPH.GroupMonodromy
public import RPH.GroupGeometry
public import RPH.LocalPermutationShifted

@[expose] public section


/-! From the simultaneous complex loops to the entire geometric
group and then to the direct product over the rational parameters. -/
noncomputable section
open Polynomial Equiv RPH.Joint RPH.RationalCover RPH.LocalPermutation
open scoped Classical
namespace RPH.GroupComparison

theorem geometric : RPH.Joint.Geometric := by
  intro d hd J _ v hi a b ha u hu
  let f := Critical.form d v
  let V := omitted f a b u
  obtain ⟨x,hx⟩ := V.finite_toSet.exists_notMem
  let t : Base V := ⟨x,hx⟩
  let P (i) := pencil f a b (u i)
  have hp : (fun i => (Critical.form d v).map RatFunc.C +
      C ((a : RatFunc ℂ) * RatFunc.X + (b : RatFunc ℂ) + (u i : RatFunc ℂ))) =
      fun i => genericLine (P i) := funext fun i => (pencil_generic f a b (u i)).symm
  apply Eq.mpr (congrArg (fun p => Function.Surjective (blocks p)) hp)
  have hc : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  obtain ⟨e,he⟩ := monodromy (generic_cover hd v hi hc b u)
    (fun i => pencil_monic hd v a b (u i)) t
  intro q
  obtain ⟨g,hg⟩ := simultaneous hd v hi a b ha u hu t (fun i => (e i).permCongr (q i))
  exact he q g (fun i => congrFun hg i)

variable {I : Type} [Fintype I] {k : ℕ}

theorem direct (d : I → ℕ) (hd : ∀ i, 2 ≤ d i ∧ d i ≤ k)
    (c b : Coeff) (u : I → ℤ) (hc : ∀ i a, c (d i) a ≠ 0) (hu : Distinct d u) :
    Direct d (fun i => generic (factors d hd c b u i)) :=
  geometric_direct geometric d hd c b u hc hu

theorem specialized (d : I → ℕ) (hd : ∀ i, 2 ≤ d i ∧ d i ≤ k)
    (c b : Coeff) (u : I → ℤ) (hc : ∀ i a, c (d i) a ≠ 0) (hu : Distinct d u)
    (z : Fin k → ℤ) (hp : Preserved (∏ i, factors d hd c b u i) z) :
    Direct d (fun i => specialize (factors d hd c b u i) z) :=
  geometric_specialization geometric d hd c b u hc hu z hp

end RPH.GroupComparison
