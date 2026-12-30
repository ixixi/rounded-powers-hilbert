module

public import RPH.JointLift

@[expose] public section


/-! Integral weighted sums test simultaneous conjugacy. -/
noncomputable section
open Polynomial Equiv RPH.Labels RPH.Ordering
open scoped Classical
namespace RPH.GroupComparison
variable {R D K α : Type} [CommRing R] [Field D] [Field K] [Algebra R D]

theorem scalar [CharZero D] [IsDomain R] [IsFractionRing R D] [IsIntegrallyClosed R]
    (φ : Points R D →+* K) (b : Points R D) (z : K)
    (hz : (minpoly R b).eval₂ (φ.comp (algebraMap R (Points R D))) z = 0) :
    ∃ σ : Absolute D, φ (act σ b) = z := by
  let P := minpoly R b
  let p := minpoly D b.val
  have hb : IsIntegral R b := Algebra.IsIntegral.isIntegral _
  have hm : P.Monic := minpoly.monic hb
  have he : p = P.map (algebraMap R D) :=
    minpoly.isIntegrallyClosed_eq_field_fractions D (AlgebraicClosure D) hb
  have hi : IsIntegral D b.val := Algebra.IsIntegral.isIntegral _
  have hir : Irreducible p := minpoly.irreducible hi
  let i : RootSpace p := ⟨b.val, mem_rootSet.mpr ⟨hir.ne_zero, minpoly.aeval _ _⟩⟩
  choose σ hσ using fun j => conjugates hir i j
  let w : RootSpace p → Points R D := fun j => act (σ j) b
  have hw (j : RootSpace p) : (w j).val = j.val := hσ j
  have hw' : Function.Injective w :=
    fun a b h => Subtype.ext (by rw [← hw a, ← hw b, h])
  have hr (j : RootSpace p) : (P.map (algebraMap R (Points R D))).eval (w j) = 0 := by
    apply Ordering.eval_zero
    rw [hw, ← aeval_map_algebraMap D, ← he]
    exact aeval_eq_zero_of_mem_rootSet j.property
  have hc : Fintype.card (RootSpace p) = (P.map (algebraMap R (Points R D))).natDegree := by
    rw [card_rootSet_eq_natDegree hir.separable (IsAlgClosed.splits _), he,
      hm.natDegree_map, hm.natDegree_map]
  obtain ⟨j,hj⟩ := lift_root φ (hm.map _) hw' hr hc (y := z)
    (by rw [map_map,← eval₂_eq_eval_map];exact hz)
  exact ⟨σ j,hj⟩

variable [Fintype α]

def test (b : α → Points R D) (f : R →+* K) (y : α → K) : Prop :=
  ∀ t : ℕ, (minpoly R (∑ i, b i * (t : Points R D)^((Fintype.equivFin α) i).val)).eval₂ f
    ((orderPoly y 1).eval (t : K)) = 0

theorem test_eval (b : α → Points R D) (φ : Points R D →+* K) :
    test b (φ.comp (algebraMap R (Points R D))) (φ ∘ b) := by
  intro t
  let w := ∑ i, b i * (t : Points R D)^((Fintype.equivFin α) i).val
  have h : (orderPoly (φ ∘ b) 1).eval (t : K) = φ w := by
    simp only [w,map_sum,map_mul,map_pow,map_natCast,orderPoly,eval_finsetSum,
      eval_monomial,Perm.one_apply,Function.comp_apply]
  rw [h,← hom_eval₂]
  exact (congrArg φ (minpoly.aeval R w)).trans (map_zero _)

theorem test_conjugate [CharZero D] [CharZero K] [IsDomain R] [IsFractionRing R D]
    [IsIntegrallyClosed R] (φ : Points R D →+* K)
    (b : α → Points R D) (h : ∀ σ : Absolute D, ∀ i, ∃ j, act σ (b i) = b j)
    (y : α → K) (hy : ∀ i, ∃ j, y i = φ (b j))
    (htest : test b (φ.comp (algebraMap R (Points R D))) y) :
    ∃ σ : Absolute D, ∀ i, φ (act σ (b i)) = y i := by
  let s := Set.range fun π : α → α => fun i => φ (b (π i))
  have : Fintype s := (Set.finite_range _).fintype
  let p : s → K[X] := fun x => orderPoly x.val 1
  have hi : Function.Injective p := by
    intro x y e
    apply Subtype.ext
    funext i
    have e' := congrArg (fun q : K[X] => q.coeff ((Fintype.equivFin α) i).val) e
    simpa only [p, order_coeff, Perm.one_apply] using e'
  have hd (x) : (p x).natDegree ≤ Fintype.card α := order_degree _ _
  obtain ⟨t, -, ht, -⟩ := separate_both hi hi hd hd
  obtain ⟨σ,he⟩ := scalar φ _ _ (htest t)
  let x : s := ⟨fun i => φ (act σ (b i)), by
    choose u hu using h σ
    exact ⟨u,funext fun i => congrArg φ (hu i).symm⟩⟩
  let z : s := ⟨y,by
    choose u hu using hy
    exact ⟨u,funext fun i => (hu i).symm⟩⟩
  have he' : x = z := by
    apply ht
    simpa only [p,x,z,orderPoly,eval_finsetSum,eval_monomial,Perm.one_apply,
      map_sum,map_mul,map_pow,map_natCast] using he
  exact ⟨σ,congrFun (congrArg Subtype.val he')⟩

end RPH.GroupComparison
