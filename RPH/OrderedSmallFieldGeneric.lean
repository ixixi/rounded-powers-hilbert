module

public import RPH.OrderedSmallFieldSquare

@[expose] public section


/-! The generic point of the residual coefficient space remains faithful
over the smaller algebraically closed field. -/
noncomputable section
namespace RPH.Ordered.SmallField
open Geometric MvPolynomial
variable {s d : ℕ} {S K : Type} [Field S] [Field K]

abbrev Tail (d s : ℕ) := {i : Fin s // d ≤ i.val}

def values (_hd : d ≤ s) (z : Fin d → K) (i : Fin s) : Residual d s K :=
  if h : i.val < d then C (z ⟨i.val,h⟩) else X ⟨i,le_of_not_gt h⟩

theorem values_map (hd : d ≤ s) (z : Fin d → K) (u : K →+* S) :
    map u ∘ values hd z = values hd (u ∘ z) := by
  funext i
  simp only [Function.comp_apply,values]
  split <;> simp

theorem values_freeze (hd : d ≤ s) (j : Params d ℂ →+* S) :
    freeze hd j ∘ X = values hd (j ∘ X) :=
  funext (freeze_X hd j)

theorem values_remaining (hd : d ≤ s) (z : Fin d → K) :
    AlgebraicIndependent K (fun i : Tail d s => values hd z i.val) := by
  have he : (fun i : Tail d s => values hd z i.val) = X := by
    funext i
    simp [values,not_lt.mpr i.property]
  rw [he]
  exact algebraicIndependent_X _ _

def Independent (u : K →+* ℂ) (z : Tail d s → ℂ) : Prop :=
  letI := u.toAlgebra
  AlgebraicIndependent K z

theorem independent_of_injective (u : K →+* ℂ) (f : Residual d s K →+* ℂ)
    (hf : Function.Injective f) (hc : f.comp C = u) (z : Tail d s → ℂ)
    (he : ∀ i, f (X i) = z i) : Independent u z := by
  let _ := u.toAlgebra
  have h : f = (aeval (R := K) z).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact (DFunLike.congr_fun hc r).trans (aeval_C z r).symm
    · intro i
      exact (he i).trans (aeval_X z i).symm
  rw [h] at hf
  exact hf

theorem residual_embedding (hd : d ≤ s) (j : Params d ℂ →+* S)
    (hj : letI := j.toAlgebra; Algebra.IsAlgebraic (Params d ℂ) S)
    (p : Params s ℂ →+* ℂ) (hp : Function.Injective p)
    (σ : S →+* ℂ) (he : p.comp (first hd) = σ.comp j) :
    ∃ q : Residual d s S →+* ℂ, Function.Injective q ∧ q.comp (freeze hd j) = p ∧
      q.comp C = σ ∧ ∀ i : Tail d s, q (X i) = p (X i.val) := by
  obtain ⟨q,hq,hc⟩ := (remaining hd j).lift p σ he
  refine ⟨q,residual_injective hd j hj q (by rwa [hq]),hq,hc,?_⟩
  rintro ⟨i,hi⟩
  simpa [freeze_X,not_lt_of_ge hi] using DFunLike.congr_fun hq (X i)

theorem independent (hd : d ≤ s) (j : Params d ℂ →+* S)
    (hj : letI := j.toAlgebra; Algebra.IsAlgebraic (Params d ℂ) S)
    (p : Params s ℂ →+* ℂ) (hp : Function.Injective p)
    (σ : S →+* ℂ) (he : p.comp (first hd) = σ.comp j) (u : K →+* S) :
    Independent (σ.comp u) (fun i : Tail d s => p (X i.val)) := by
  obtain ⟨q,hq,_,hc,hx⟩ := residual_embedding hd j hj p hp σ he
  refine independent_of_injective _ (q.comp (map u)) (hq.comp (map_injective _ u.injective)) ?_ _ ?_
  · ext r
    simp only [RingHom.comp_apply,map_C]
    exact DFunLike.congr_fun hc (u r)
  · intro i
    rw [RingHom.comp_apply,map_X,hx]

end RPH.Ordered.SmallField
