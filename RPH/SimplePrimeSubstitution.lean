module

public import RPH.SimplePrimeCriterion
public import RPH.SimplePrimeExtension
public import RPH.SimplePrimeRecover
public import RPH.GenericFields

@[expose] public section


/-! Squarefreeness of the actual Laurent substitution for arbitrary moving parameters. -/
noncomputable section
open scoped Classical
open RPH.Laurent RPH.GenericLaurent RPH.Projection RPH.GenericBack RPH.Sparse MvPolynomial
namespace RPH.SimplePrime

variable {K E : Type} [Field K] [NumberField K] [Field E] {k c p l : ℕ}
    {a : ℕ → Fin k → ℝ} (f : LocalFrame a K) (P : Split (f.W c) p l)
    (ρ : K →+* E) (b : Fin p → E) (τ : E →+* ℂ)

def translated (j : Fin p) : Sparse.R f.s :=
  rows f P j + algebraMap ℂ _ (τ (b j))

theorem translated_robust (hr : RowsRobust f P) :
    Robust (grad ∘ translated f P b τ) := by
  have e : grad ∘ translated f P b τ = grad ∘ rows f P := by
    funext j
    simp only [Function.comp_apply,translated,grad_add,grad_const,add_zero]
  rw [e]
  exact hr

theorem extend_projected (ht : ∀ x : K, τ (ρ x) = f.incl x) (j : Fin p) :
    extend τ f.s l (projected f P ρ j) = C (rows f P j) := by
  simp only [projected,rows,map_sum,map_mul,extend_torus,extend_constant,ht]

theorem extend_coordinates (ht : ∀ x : K, τ (ρ x) = f.incl x) (i : Fin k) :
    extend τ f.s l (GenericBack.coordinates f P ρ b i) =
      recover P ((coeffMap τ f.s l).comp ρ) (C ∘ translated f P b τ) X i := by
  rw [GenericBack.coordinates,map_recover]
  have hy : (extend τ f.s l ∘ fun j => projected f P ρ j + algebraMap E _ (b j)) =
      C ∘ translated f P b τ := by
    funext j
    simp only [Function.comp_apply,map_add,extend_projected f P ρ τ ht,extend_constant,translated]
  rw [hy,show (extend τ f.s l ∘ affineMon E f.s) = X from funext (extend_affine τ)]
  exact congrArg (fun ψ => recover P ψ (C ∘ translated f P b τ) X i)
    (RingHom.ext fun x => extend_constant τ (ρ x))

theorem partialD_coeffMap {s t : ℕ} (i : Fin s ⊕ Fin t) (x : E) :
    partialD i (coeffMap τ s t x) = 0 := by
  cases i with
  | inl i =>
    change torusD i (C (algebraMap ℂ (Sparse.R s) (τ x)) : Mixed s t) = 0
    rw [torusD_C,euler_const,map_zero]
  | inr i => exact pderiv_C

theorem substitution_test (ht : ∀ x : K, τ (ρ x) = f.incl x) (hr : RowsRobust f P) :
    Test ((extend τ f.s l).comp (substitution f P ρ b)) partialD := by
  refine ⟨?_,partialD_mul,?_⟩
  · intro i x
    rw [RingHom.comp_apply,substitution,eval₂Hom_C,extend_constant]
    exact partialD_coeffMap τ i x
  · intro q hq v hv
    simp only [RingHom.comp_apply,substitution,eval₂Hom_X',extend_coordinates f P ρ b τ ht] at hv
    exact recover_detect P ((coeffMap τ f.s l).comp ρ) (fun i x => partialD_coeffMap τ i (ρ x))
      _ (translated_robust f P b τ hr) v hq hv

/-- Height-one row independence suffices for an arbitrary reduced polynomial over the
parameter field. The translation and the polynomial are allowed to vary together. -/
theorem substitution_squarefree [Countable E] (hr : RowsRobust f P) {G : Params k E}
    (hG : Squarefree G) : Squarefree (substitution f P ρ b G) := by
  let _ : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  obtain ⟨τ,ht⟩ := GenericFields.extend ρ f.incl.toRingHom
  have := τ.charZero
  have := LaurentNormal.factorial ℂ f.s 0
  exact descend τ ((substitution_test f P ρ b τ ht hr).squarefree hG)

end RPH.SimplePrime
