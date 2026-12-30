module

public import OAI.NumberTheory.Vojta.Statements
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

@[expose] public section


/-! Bigness in the normalization of the truncated height inequality.
The number of independent sections is allowed to vary with the degree. -/
noncomputable section
open Filter CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} (π : X ⟶ sp K)
    [AlgebraicGeometry.IsIntegral X] [IsProper π] (H : X.Modules)

theorem big_of_sections (setup : Setup) (hh : IsLine H)
    (d : ℕ) (hd : topologicalKrullDim X = d) (C : ℕ)
    (h : ∃ᶠ n : ℕ in atTop,
      letI := globals π (tensorPow H n)
      ∃ (I : Type) (_ : Fintype I) (s : I → Γ(tensorPow H n, ⊤)),
        LinearIndependent K s ∧ n ^ d ≤ C * Fintype.card I) :
    Big π H := by
  refine ⟨d,hd,C,h.mono ?_⟩
  intro n hn
  let := globals π (tensorPow H n)
  obtain ⟨I,hI,s,hs,hc⟩ := hn
  have : FiniteDimensional K Γ(tensorPow H n, ⊤) :=
    (setup.variety π).finite _ ((setup.line X).powers H hh n)
  exact hc.trans (Nat.mul_le_mul_left _ hs.fintype_card_le_finrank)

omit [CharZero K] [AlgebraicGeometry.IsIntegral X] [IsProper π] in
theorem monomial_independent {Ω I : Type} [CommRing Ω] [Algebra K Ω]
    [Fintype I] {u : I → Ω} (hu : AlgebraicIndependent K u) (n : ℕ) :
    LinearIndependent K (fun a : I → Fin (n+1) => ∏ i, u i ^ (a i).val) := by
  let e (a : I → Fin (n+1)) := Finsupp.equivFunOnFinite.symm (fun i => (a i).val)
  have he : Function.Injective e := by
    intro a b h
    have h' := Finsupp.equivFunOnFinite.symm.injective h
    exact funext fun i => Fin.ext (congrFun h' i)
  have h := ((MvPolynomial.basisMonomials I K).linearIndependent.comp e he).map'
    (MvPolynomial.aeval u).toLinearMap
    (LinearMap.ker_eq_bot.mpr (algebraicIndependent_iff_injective_aeval.mp hu))
  simpa [Function.comp_def,MvPolynomial.coe_basisMonomials,MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype,e] using h

end RPH.ModelHeight
