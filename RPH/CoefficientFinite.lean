module

public import RPH.CoefficientChart

@[expose] public section


/-! Finite modules over the full coefficient rings, also on the
discriminant and on reciprocal branch points. -/
noncomputable section
open scoped Classical
open RPH.FreeClosure
namespace RPH.Coefficient
variable {s N : ℕ} {k R : Type} [CommRing k] [CommRing R] [Nontrivial R] [Algebra k R]

theorem finite_free (y : Fin s → Rˣ) (h : Generated k y) (hn : 0 < N) :
    Module.Finite (freeRing k N y) R := by
  let B := freeRing k N y
  let a := ((∏ i, y i ^ N)⁻¹ : Rˣ).val
  have ha : a ∈ B := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hm : a * (∏ i, powered N y i) = 1 := by
    change a * (∏ i, Units.coeHom R (y i ^ N)) = 1
    rw [← map_prod]
    exact Units.inv_mul _
  have he (j : Fin (Fintype.card (Fin s))) : first (Fintype.card (Fin s)) (powered N y) j ∈ B :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_range_self
      (f := first s (powered N y)) (Fin.cast (Fintype.card_fin s) j)))
  exact finite_generators y h B (fun i => power_integral B hn _ he _ ha hm i _ rfl)

theorem finite_product (y : Fin s → Rˣ) (h : Generated k y) (hn : 0 < N) (c : kˣ) :
    Module.Finite (productRing k N c y) R := by
  let b := Units.map (algebraMap k R).toMonoidHom c
  let x := fixed N b y
  let B := productRing k N c y
  have ha : (↑(b⁻¹) : R) ∈ B := B.algebraMap_mem (↑(c⁻¹) : k)
  have hm : (↑(b⁻¹) : R) * (∏ i, x i) = 1 := by
    rw [fixed_prod,Units.inv_mul]
  have he (j : Fin (Fintype.card (Index s))) : first (Fintype.card (Index s)) x j ∈ B := by
    by_cases hj : j.val < s
    · exact Algebra.subset_adjoin (Set.mem_range_self (f := first s x) ⟨j.val,hj⟩)
    have hc : Fintype.card (Index s) = s+1 := by simp [Index]
    have h1 := j.isLt
    rw [first,show j.val+1 = Fintype.card (Index s) by omega,last,fixed_prod]
    exact B.algebraMap_mem (c : k)
  exact finite_generators y h B (fun i => power_integral B hn x he _ ha hm (.inl i) _ rfl)

theorem finite_pair (y : Fin s → Rˣ) (h : Generated k y) (hn : 0 < N) :
    Module.Finite (pairRing k N y) R := by
  let B := pairRing k N y
  have he (j : Fin (Fintype.card (Fin s))) : first (Fintype.card (Fin s)) (side N ∘ y) j ∈ B :=
    Algebra.subset_adjoin (Set.mem_range_self (f := first s (side N ∘ y))
      (Fin.cast (Fintype.card_fin s) j))
  exact finite_generators y h B (fun i => both_integral B hn _ (root_integral B _ he i))

end RPH.Coefficient
