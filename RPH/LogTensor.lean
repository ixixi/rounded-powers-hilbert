module

public import RPH.LogRational
public import RPH.HeightBigTensor

@[expose] public section


/-! Evaluation on the tensor product identified with the log canonical
line. Both factors may be local sections. -/
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.ModelHeight.Fibre
open scoped TensorProduct
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {X : Scheme.{0}} {C B H : X.Modules} {Ω : Type} [Field Ω] {x : X}
    {σ : O x →+* Ω}

def evalFrom (σ : O x →+* Ω) (φ : stalk C x →ₗ[O x] O x) : Eval (presheaf C) σ where
  eval := σ.toAddMonoidHom.comp φ.toAddMonoidHom
  smul := by
    intro r s
    change σ (φ (r • s)) = σ r * σ (φ s)
    exact (congrArg σ (map_smul φ r (show stalk C x from s))).trans (map_mul _ _ _)

def localEvalComp (e : LocalEval (presheaf B) σ) (g : H ⟶ B) :
    LocalEval (presheaf H) σ where
  eval U h := (e.eval U h).comp (g.app U).hom
  smul U h r s := by
    apply (congrArg (e.eval U h) (map_smul (g.val.app (op U)).hom
      (show X.ringCatSheaf.obj.obj (op U) from r) (show H.val.obj (op U) from s))).trans
    exact e.smul U h r _
  res i hv s := by
    apply (congrArg (e.eval _ hv) (PresheafOfModules.naturality_apply g.val i.op s)).trans
    exact e.res i hv _

theorem tensor_eval (e : H ≅ tensor C B)
    (φ : stalk C x →ₗ[O x] O x) (ψ : stalk B x →ₗ[O x] O x) :
    ∃ F : LocalEval (presheaf H) σ,
      ∀ (U : X.Opens) (h : x ∈ U) (s : Γ(C,U)) (t : Γ(B,U)),
        ∃ r : Γ(H,U), F.eval U h r =
          σ (φ (germ C s x h)) * σ (ψ (germ B t x h)) := by
  let P := prodPre (presheaf C) (presheaf B)
  let G := (evalFrom σ φ).localEval.mul (evalFrom σ ψ).localEval
  refine ⟨localEvalComp G.extend.localEval e.hom,fun U h s t => ?_⟩
  let q : Γ(tensor C B,U) := sectionMap P U (s ⊗ₜ[Γ(X,U)] t)
  have he : e.hom.app U (e.inv.app U q) = q := by
    exact congrArg (fun j : tensor C B ⟶ tensor C B => j.app U q) e.inv_hom_id
  refine ⟨e.inv.app U q,?_⟩
  change G.extend.localEval.eval U h (e.hom.app U (e.inv.app U q)) = _
  rw [he]
  exact G.extend_germ U h (s ⊗ₜ[Γ(X,U)] t)

theorem eval_scalar (F : LocalEval (presheaf H) σ) (θ : StalkCoordinates H) :
    ∃ k : Ω, ∀ (U : X.Opens) (h : x ∈ U) (s : Γ(H,U)),
      F.eval U h s = k * σ (θ x (germ H s x h)) := by
  refine ⟨F.toEval.eval ((θ x).symm 1),fun U h s => ?_⟩
  have he (v : stalk H x) : θ x v • (θ x).symm 1 = v := by
    apply (θ x).injective
    rw [map_smul,smul_eq_mul,LinearEquiv.apply_symm_apply,mul_one]
  rw [mul_comm]
  exact (F.desc_germ U h s).symm.trans ((congrArg F.toEval.eval (he (germ H s x h)).symm).trans
    (F.toEval.smul _ _))

end RPH.LogForm
