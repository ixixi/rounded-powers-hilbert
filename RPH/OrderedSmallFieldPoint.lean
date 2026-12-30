module

public import RPH.OrderedSmallFieldData

@[expose] public section


/-! Use the actual generic top coefficients. The embedding of their full
constant field and the embedding of the smaller closure are compatible. -/
noncomputable section
namespace RPH.Ordered.SmallField
open Geometric MvPolynomial
variable {d s N : ℕ} {L : Type} [Field L] [Algebra ℂ L]

def AtPoint (hd : d ≤ s) (z : Fin s → L) (κ : L →+* ℂ)
    (l ρ : ℂˣ) (N : ℕ) (a b : Bool) : Prop :=
  let T := IntermediateField.adjoin ℂ (Set.range (z ∘ Fin.castLE hd))
  let p := κ.comp (params z)
  let S := AlgebraicClosure T
  ∃ (j : Params d ℂ →+* T) (σ : S →+* ℂ),
    (letI := j.toAlgebra; IsFractionRing (Params d ℂ) T) ∧
    (algebraMap T L).comp j = (aeval (z ∘ Fin.castLE hd)).toRingHom ∧
    σ.comp (algebraMap T S) = κ.comp (algebraMap T L) ∧
    p.comp (first hd) = σ.comp ((algebraMap T S).comp j) ∧
    Descent hd ((algebraMap T S).comp j) p σ l ρ N a b

theorem at_point (hd : d ≤ s) (hs : 0 < s) (z : Fin s → L) (hi : AlgebraicIndependent ℂ z)
    (κ : L →+* ℂ) {l : ℂˣ} (hl : l^N = -1) (ρ : ℂˣ) (a b : Bool)
    (hr : avoid b (equation s N ρ a) ≠ 0) : AtPoint hd z κ l ρ N a b := by
  let T := IntermediateField.adjoin ℂ (Set.range (z ∘ Fin.castLE hd))
  let S := AlgebraicClosure T
  obtain ⟨j,hj,hj'⟩ := initial _ (hi.comp _ (Fin.castLE_injective hd))
  have h' : (params z).comp (first hd) = (algebraMap T L).comp j := by
    rw [hj']
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [first,params]
  obtain ⟨σ,hσ⟩ := lift_constants T (κ.comp (algebraMap T L))
  have he : (κ.comp (params z)).comp (first hd) = σ.comp ((algebraMap T S).comp j) := by
    rw [RingHom.comp_assoc,h',← RingHom.comp_assoc,← hσ]; rfl
  have hp : Function.Injective (κ.comp (params z)) := κ.injective.comp
    (show Function.Injective (params z) from hi)
  exact ⟨j,σ,hj,hj',hσ,he,descent hd hs _ (fraction_algebraic j hj S)
    _ hp σ he hl ρ a b hr⟩

end RPH.Ordered.SmallField
