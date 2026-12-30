module

public import RPH.SimplePrimeEval
public import RPH.DiscInject

@[expose] public section


/-! A finite place uses the zero affine chart. Hence a polynomial in the
affine variables alone has zero logarithmic slope at every finite place. -/
noncomputable section
open NumberField Filter RPH.Projection RPH.Moving RPH.Parameters RPH.GenericGerms
open RPH.GenericLaurent RPH.GenericTranslation RPH.GenericObservations RPH.Series
open RPH.GenericIndependence RPH.Laurent RPH.Box RPH.Weighted RPH.WeightedTranslation
open RPH.GenericLinear RPH.GenericWeights AddMonoidAlgebra
open scoped Classical
namespace RPH.SimplePrime
variable {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {K : Type} [Field K] [NumberField K]
    (f : LocalFrame a K) (P : Split (f.W c) p l) {E : Type} [Field E] [Algebra K E]

theorem finite_transform (F : RingOf E f.s l) (S : Finset (FinitePlace K)) (v : ↥S) :
    transform f E P (S := S) (.inr v) F = F := by
  have hv : absolute (S := S) (.inr v) = placeOf f (.inr v.val.maximalIdeal) := by
    change v.val.val = (FinitePlace.mk v.val.maximalIdeal).val
    rw [FinitePlace.mk_maximalIdeal]
  have hc : chartAt f E P (S := S) (.inr v) = 0 := by
    rw [chartAt_eq f P hv]
    funext e j
    exact map_zero _
  rw [transform,hc,translate_apply]
  induction F using AddMonoidAlgebra.induction with
  | zero => exact map_zero _
  | single_add x a F _ _ ih =>
    let u := ofLex (ofLex x).1
    let I := ofLex (ofLex x).2
    change forward _ (single (exponent u I) a + F) = single (exponent u I) a + F
    rw [map_add,ih,single_eq]
    simp only [map_mul,forward_constant,mon,powProduct,map_prod,map_pow,forward_torus,
      forward_affine,Pi.zero_apply,zero_smul,Finset.sum_const_zero,add_zero]

theorem theta_affine (Q : MvPolynomial (Fin l) E) (S : Finset (FinitePlace K)) (v : ↥S) :
    theta f P (S := S) (.inr v) (MvPolynomial.aeval (affineMon E f.s) Q) = 0 := by
  by_cases h : MvPolynomial.aeval (affineMon E f.s) Q = 0
  · simp [h,theta]
  obtain ⟨x,hx,heq⟩ := theta_leads f P h (S := S) (.inr v)
  rw [finite_transform] at hx
  have hz : ofLex (ofLex x).1 = 0 := by
    funext i
    let w : Exponent f.s l →+ ℤ := {
      toFun := fun u => ofLex (ofLex u).1 i
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    have hu := Disc.affine_bound Q w (fun _ => rfl) x hx.1
    have hl := Disc.affine_bound Q (-w) (fun _ => rfl) x hx.1
    rw [AddMonoidHom.neg_apply] at hl
    change w x = 0
    omega
  rw [heq]
  change Weighted.lambda f (S := S) (.inr v) (ofLex (ofLex x).1) = 0
  rw [hz,map_zero]

end RPH.SimplePrime
