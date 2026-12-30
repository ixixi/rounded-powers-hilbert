module

public import RPH.LogUniversal
public import RPH.LogFibre

@[expose] public section


/-! Identify the stalks of the sheaf in the canonical bundle definition
with the algebraic differentials used for the determinant computation. -/
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry OAI.NumberTheory.Vojta
open Module KaehlerDifferential
open scoped Classical
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ sp K} {M : X.Modules}
    (d : Relative π M) (hd : ∀ N : X.Modules, Function.Bijective (fun h : M ⟶ N =>
      d.postcomp h.val)) (y : X)

include hd in
theorem stalk_differentials {ι κ : Type} [Finite ι] [Finite κ]
    (a : Basis ι (O y) (stalk M y)) :
    let _ := (baseGerm π y).toAlgebra
    ∀ _b : Basis κ (O y) (KaehlerDifferential K (O y)),
      ∃ e : stalk M y ≃ₗ[O y] KaehlerDifferential K (O y),
        ∀ r, e (stalkD d y r) = D K (O y) r := by
  let _ := (baseGerm π y).toAlgebra
  intro _ b
  choose φ hφ using fun i => stalk_factor d hd y ((b.coord i).compDer (D K (O y)))
  choose δ hδ using fun j => derive_stalk d y (a.coord j)
  let g := b.equivFun.symm.toLinearMap.comp (LinearMap.pi φ)
  let f := a.equivFun.symm.toLinearMap.comp
    (LinearMap.pi fun j => (δ j).liftKaehlerDifferential)
  have hg (r) : g (stalkD d y r) = D K (O y) r := by
    apply b.equivFun.injective
    unfold g
    rw [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
    exact funext fun i => hφ i r
  have hf (r) : f (D K (O y) r) = stalkD d y r := by
    apply a.equivFun.injective
    unfold f
    rw [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
    exact funext fun j => ((δ j).liftKaehlerDifferential_comp_D r).trans (hδ j r)
  have hl : Function.LeftInverse f g := by
    intro s
    apply a.equivFun.injective
    funext i
    have hh := stalk_unique d hd y ((a.coord i).comp (f.comp g)) (a.coord i)
      (fun r => by simp only [LinearMap.comp_apply,hg,hf])
    exact DFunLike.congr_fun hh s
  have hr : Function.RightInverse f g := by
    have hh : g.comp f = LinearMap.id := by
      apply Derivation.liftKaehlerDifferential_unique
      apply Derivation.ext
      intro r
      change g (f (D K (O y) r)) = D K (O y) r
      rw [hf,hg]
    exact fun r => DFunLike.congr_fun hh r
  exact ⟨LinearEquiv.ofLinearMap g f (LinearMap.ext hr) (LinearMap.ext hl),hg⟩

end RPH.LogForm
