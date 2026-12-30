module

public import RPH.Ordering

@[expose] public section

/-! Simultaneous comparison of integral roots along a diagonal. -/
noncomputable section
open Polynomial Equiv RPH.Labels RPH.Ordering
open scoped Classical
namespace RPH.Joint

variable {R D K : Type} [CommRing R] [Field D] [Field K] [Algebra R D]

theorem compare_scalar [CharZero D] [IsDomain R] [IsFractionRing R D] [IsIntegrallyClosed R]
    (φ ψ : Points R D →+* K)
    (hφ : ψ.comp (algebraMap R (Points R D)) = φ.comp (algebraMap R (Points R D)))
    (b : Points R D) : ∃ σ : Absolute D, φ (act σ b) = ψ b := by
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
  obtain ⟨j, hj⟩ := lift_root φ (hm.map _) hw' hr hc (y := ψ b) (by
    rw [map_map, ← eval₂_eq_eval_map, ← hφ]
    refine (hom_eval₂ P (algebraMap R (Points R D)) ψ b).symm.trans ?_
    change ψ (aeval b (minpoly R b)) = 0
    rw [minpoly.aeval, map_zero])
  exact ⟨σ j, hj⟩


theorem compare_tuple [CharZero D] [CharZero K] [IsDomain R] [IsFractionRing R D]
    [IsIntegrallyClosed R] (φ ψ : Points R D →+* K)
    (hφ : ψ.comp (algebraMap R (Points R D)) = φ.comp (algebraMap R (Points R D)))
    {α : Type} [Fintype α] (b : α → Points R D)
    (h : ∀ σ : Absolute D, ∀ i, ∃ j, act σ (b i) = b j)
    (hψ : ∀ i, ∃ j, ψ (b i) = φ (b j)) :
    ∃ σ : Absolute D, ∀ i, φ (act σ (b i)) = ψ (b i) := by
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
  obtain ⟨σ, he⟩ := compare_scalar φ ψ hφ
    (∑ i, b i * (t : Points R D) ^ ((Fintype.equivFin α) i).val)
  let x : s := ⟨fun i => φ (act σ (b i)), by
    choose u hu using h σ
    exact ⟨u,funext fun i => congrArg φ (hu i).symm⟩⟩
  let y : s := ⟨fun i => ψ (b i), by
    choose u hu using hψ
    exact ⟨u,funext fun i => (hu i).symm⟩⟩
  have he' : x = y := by
    apply ht
    simp only [p, x, y, orderPoly, eval_finsetSum, eval_monomial, Perm.one_apply]
    simpa only [map_sum,map_mul,map_pow,map_natCast] using he
  exact ⟨σ,congrFun (congrArg Subtype.val he')⟩

end RPH.Joint
