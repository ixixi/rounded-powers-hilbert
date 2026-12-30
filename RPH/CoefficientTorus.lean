module

public import RPH.CoefficientLaurent

@[expose] public section


/-! The concrete Laurent rings and the coefficient lists used for
the relative algebraic closure argument. -/
noncomputable section
open scoped Classical
open RPH.FreeClosure
namespace RPH.Coefficient
attribute [local instance 2000] chartAlgebra
variable {s N : ℕ}

theorem generators (s : ℕ) : Generated ℂ (@Y s) := by
  let : IsLocalization.Away (∏ i : Fin s, (MvPolynomial.X i : Params s ℂ)) (A s) :=
    inferInstanceAs (IsLocalization (Submonoid.powers (den s)) (A s))
  exact generated _ fun _ => rfl

theorem free_last (s N : ℕ) :
    (↑((∏ i : Fin s, Y i ^ N)⁻¹) : A s) * elem (powered N (@Y s)) s = 1 := by
  have he := last (powered N (@Y s))
  rw [Fintype.card_fin] at he
  rw [he]
  change _ * (∏ i : Fin s, Units.coeHom (A s) (Y i ^ N)) = 1
  rw [← map_prod]
  exact Units.inv_mul _

theorem free_finite (s : ℕ) (hn : 0 < N) :
    Module.Finite (Algebra.adjoin ℂ (insert (↑((∏ i : Fin s, Y i ^ N)⁻¹) : A s)
      (Set.range (topE s (powered N (@Y s)))))) (A s) := by
  rw [← first_eq_topE]
  exact finite_free _ (generators s) hn

theorem fixed_lifts (N : ℕ) (ρ : ℂˣ) :
    fixed N (cunit (A s) (ρ ^ N)) (@Y s) = prodVars s N ρ := by
  rw [map_pow,fixed_eq]
  rfl

theorem product_finite (s : ℕ) (hn : 0 < N) (ρ : ℂˣ) :
    Module.Finite (Algebra.adjoin ℂ (Set.range (topE s (prodVars s N ρ)))) (A s) := by
  rw [← first_eq_topE,← fixed_lifts]
  exact finite_product _ (generators s) hn (ρ ^ N)

theorem pair_finite (s : ℕ) (hn : 0 < N) :
    Module.Finite (Algebra.adjoin ℂ (Set.range (topE s (side N ∘ @Y s)))) (A s) := by
  rw [← first_eq_topE]
  exact finite_pair _ (generators s) hn

end RPH.Coefficient
