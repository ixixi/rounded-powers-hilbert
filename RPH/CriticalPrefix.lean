module

public import RPH.Regular
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section


/-! A nonempty coefficient open remains nonempty over prescribed generic top coefficients. -/
noncomputable section
open MvPolynomial
namespace RPH.Critical
variable {A K : Type} [Field A] [Field K] [Algebra A K]
variable {p n : ℕ}

/-- Constrain the first p variables, leaving the rest as free coefficients. -/
def freeze (u : Fin p → K) (i : Fin n) : Params n K :=
  if h : i.val < p then C (u ⟨i.val,h⟩) else X i


theorem choose_suffix [Infinite A] (h : p ≤ n) (u : Fin p → K)
    (hu : AlgebraicIndependent A u) {P : Params n A} (hn : P ≠ 0) :
    ∃ v : Fin n → K, v ∘ Fin.castLE h = u ∧ aeval v P ≠ 0 := by
  by_contra! he
  apply hn
  apply MvPolynomial.funext
  intro z
  let w : Fin n → Params p A :=
    fun i => if b : i.val < p then X ⟨i.val,b⟩ else C (z i)
  have hw : (aeval u ∘ w) ∘ Fin.castLE h = u := by
    funext i
    simp [w,i.isLt]
  have h₁ : ((aeval u).comp (aeval w) : Params n A →ₐ[A] K) = aeval (aeval u ∘ w) := by
    apply algHom_ext
    intro i
    simp
  have hp : aeval w P = 0 := hu (by rw [← AlgHom.comp_apply,h₁,he _ hw,map_zero])
  let y := z ∘ Fin.castLE h
  have h₂ : (eval y).comp (aeval w).toRingHom = eval z := by
    apply ringHom_ext'
    · ext a
      simp
    intro i
    simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
      aeval_X,eval_X,w]
    split <;> simp [y]
  rw [← h₂,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,hp,map_zero,map_zero]

theorem freeze_ne [Infinite A] (h : p ≤ n) (u : Fin p → K)
    (hu : AlgebraicIndependent A u) {P : Params n A} (hn : P ≠ 0) :
    eval₂ (C.comp (algebraMap A K)) (freeze u) P ≠ 0 := by
  obtain ⟨v,hv,he⟩ := choose_suffix h u hu hn
  have hf : (fun i : Fin n => eval v (freeze u i)) = v := by
    funext i
    rw [freeze]
    split
    · rename_i hi
      rw [eval_C,← hv]
      rfl
    · rw [eval_X]
  have hg : (eval v).comp (C.comp (algebraMap A K)) = algebraMap A K := by
    ext x
    simp
  intro hz
  have hh := congrArg (eval v) hz
  rw [eval_eval₂,hf,hg,map_zero] at hh
  exact he hh

end RPH.Critical
