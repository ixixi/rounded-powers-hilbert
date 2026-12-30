module

public import RPH.CoefficientIntegral

@[expose] public section


/-! Laurent generators and the three full coefficient subalgebras. -/
noncomputable section
open scoped Classical
open RPH.FreeClosure
namespace RPH.Coefficient
variable {s N : ℕ} {R : Type} [CommRing R]

def complete (c : Rˣ) (y : Fin s → Rˣ) : Index s → Rˣ :=
  Sum.elim y (fun _ => c / ∏ i, y i)

theorem complete_prod (c : Rˣ) (y : Fin s → Rˣ) :
    ∏ i, complete c y i = c := by
  rw [Fintype.prod_sum_type]
  simp [complete]

theorem complete_pow (c : Rˣ) (y : Fin s → Rˣ) (N : ℕ) :
    (fun i => complete c y i ^ N) = complete (c ^ N) (fun i => y i ^ N) := by
  funext i
  cases i with
  | inl _ => rfl
  | inr _ => simp [complete, div_pow,Finset.prod_pow]

def fixed (N : ℕ) (c : Rˣ) (y : Fin s → Rˣ) : Index s → R :=
  fun i => (complete c (fun j => y j ^ N) i : R)

theorem fixed_eq (N : ℕ) (ρ : Rˣ) (y : Fin s → Rˣ) :
    fixed N (ρ ^ N) y = powered N (complete ρ y) := by
  unfold fixed
  rw [← complete_pow]
  rfl

theorem fixed_prod (N : ℕ) (c : Rˣ) (y : Fin s → Rˣ) :
    ∏ i, fixed N c y i = (c : R) := by
  change (∏ i, Units.coeHom R (complete c (fun j => y j ^ N) i)) = _
  rw [← map_prod,complete_prod]
  rfl

variable (k : Type) [CommRing k] [Algebra k R]

def Generated (y : Fin s → Rˣ) : Prop :=
  ∀ T : Subalgebra k R, (∀ i, (y i : R) ∈ T ∧ ((y i)⁻¹ : Rˣ).val ∈ T) → ∀ x, x ∈ T

def freeRing (N : ℕ) (y : Fin s → Rˣ) : Subalgebra k R :=
  Algebra.adjoin k (insert ((∏ i, y i ^ N)⁻¹ : Rˣ).val
    (Set.range (first s (powered N y))))

def productRing (N : ℕ) (c : kˣ) (y : Fin s → Rˣ) : Subalgebra k R :=
  Algebra.adjoin k (Set.range (first s (fixed N (Units.map (algebraMap k R).toMonoidHom c) y)))

def pairRing (N : ℕ) (y : Fin s → Rˣ) : Subalgebra k R :=
  Algebra.adjoin k (Set.range (first s (side N ∘ y)))

variable {k}

theorem finite_generators (y : Fin s → Rˣ) (h : Generated k y) (B : Subalgebra k R)
    (hi : ∀ i, IsIntegral B (y i : R) ∧ IsIntegral B ((y i)⁻¹ : Rˣ).val) :
    Module.Finite B R := by
  let x (i : Fin s) := (y i : R)
  let z (i : Fin s) := ((y i)⁻¹ : Rˣ).val
  let W := Set.range x ∪ Set.range z
  let T := Algebra.adjoin B W
  have ht : Module.Finite B T := by
    refine Algebra.finite_adjoin_of_finite_of_isIntegral
      ((Set.finite_range x).union (Set.finite_range z)) ?_
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact (hi i).1
    · exact (hi i).2
  have hx : ∀ a, a ∈ T := h (T.restrictScalars k) (fun i =>
    ⟨Algebra.subset_adjoin (R := B) (s := W) (.inl ⟨i,rfl⟩),
     Algebra.subset_adjoin (R := B) (s := W) (.inr ⟨i,rfl⟩)⟩)
  exact Module.Finite.of_surjective T.val.toLinearMap (fun a => ⟨⟨a,hx a⟩,rfl⟩)

end RPH.Coefficient
