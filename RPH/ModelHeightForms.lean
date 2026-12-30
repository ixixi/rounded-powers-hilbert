module

public import RPH.ModelHeightHomogeneous
public import RPH.HeightBigPower

@[expose] public section


/-! Polynomials of total degree at most n give global sections in degree
n, with a common trivialization at the chosen field-valued point. -/
noncomputable section
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta MvPolynomial
open scoped Classical
namespace RPH.ModelHeight.Fibre
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {α K Ω E : Type} [Fintype α] [Field K] [Field E] [Field Ω]
    {X : Scheme.{0}} {H : X.Modules} {z : X} {σ : O z →+* Ω}

theorem Product.monomial_degree {b : LocalEval (presheaf H) σ} {u : α → Ω}
    (h : ∀ i, Product b 1 (u i)) (h₀ : Product b 1 1)
    (d : α →₀ ℕ) (n : ℕ) (hd : (d.sum fun _ e => e) ≤ n) :
    Product b n (∏ i, u i ^ d i) := by
  have hp (s : Finset α) : Product b (∑ i ∈ s, d i) (∏ i ∈ s, u i ^ d i) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.prod_empty]; exact .one
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.prod_insert hi]
      exact ((h i).pow (d i)).mul ih
  have hle : (∑ i, d i) ≤ n := by
    rw [Finsupp.sum_fintype] at hd
    · exact hd
    · intro
      rfl
  have hh := (hp Finset.univ).mul (h₀.pow (n - ∑ i, d i))
  rwa [one_pow,mul_one,Nat.add_sub_of_le hle] at hh

variable [Algebra K Ω] {π : X ⟶ sp K} (y : sp Ω ⟶ X)
    (hy : y ≫ π = spMap (algebraMap K Ω))

include hy in
theorem polynomials (b : LocalEval (presheaf H) (evalAt y)) {u : α → Ω}
    (h : ∀ i, Product b 1 (u i)) (h₀ : Product b 1 1) (n : ℕ) :
    ∃ c : LocalEval (presheaf (tensorPow H n)) (evalAt y),
      ∀ P : MvPolynomial α K, P.totalDegree ≤ n →
        ∃ s : Γ(tensorPow H n,⊤), c.eval ⊤ trivial s = aeval u P := by
  obtain ⟨c,hc⟩ := realize b n
  refine ⟨c,?_⟩
  intro P hP
  let := globals π (tensorPow H n)
  let g := globalMap y hy c
  change aeval u P ∈ LinearMap.range g
  rw [aeval_def,eval₂_eq']
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (hc _ (Product.monomial_degree h h₀ d n
    ((le_totalDegree hd).trans hP)))

end RPH.ModelHeight.Fibre
