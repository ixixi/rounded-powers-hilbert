module

public import RPH.LogTensor

@[expose] public section


/-! A local tensor product of generators is again a generator, including
after transporting by a line bundle isomorphism. -/
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.ModelHeight.Fibre
open scoped TensorProduct
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {X : Scheme.{0}} {C B H : X.Modules} {Ω : Type} [Field Ω] {x : X}
    {σ : O x →+* Ω} {U : X.Opens}

theorem generate_test (θ : StalkCoordinates H) (s : Γ(H,U)) (hx : x ∈ U) :
    Generates H s x hx ↔ IsUnit (θ x (germ H s x hx)) := by
  constructor
  · intro h
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp
      (show (θ x).symm 1 ∈ Submodule.span (O x) {germ H s x hx} by
        rw [h]
        exact Submodule.mem_top)
    have hh := congrArg (θ x) hr
    rw [map_smul,smul_eq_mul,LinearEquiv.apply_symm_apply] at hh
    exact isUnit_of_mul_isUnit_right (hh.symm ▸ isUnit_one)
  intro h
  have he (v : stalk H x) : θ x v • (θ x).symm 1 = v := by
    apply (θ x).injective
    rw [map_smul,smul_eq_mul,LinearEquiv.apply_symm_apply,mul_one]
  change Submodule.span (O x) {germ H s x hx} = ⊤
  rw [← he (germ H s x hx),Submodule.span_singleton_smul_eq h]
  exact eq_top_iff.mpr fun v _ => Submodule.mem_span_singleton.mpr ⟨_,he v⟩

theorem eval_generates [IsLocalHom σ] (θ : StalkCoordinates H)
    (e : LocalEval (presheaf H) σ) (s : Γ(H,U)) (hx : x ∈ U)
    (h : e.eval U hx s ≠ 0) : Generates H s x hx := by
  obtain ⟨k,hk⟩ := eval_scalar e θ
  rw [hk] at h
  exact (generate_test θ s hx).mpr (isUnit_of_map_unit σ _
    ((isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul h))))

theorem generates_unit (θ : StalkCoordinates H) (φ : stalk H x →ₗ[O x] O x)
    (s : Γ(H,U)) (hx : x ∈ U) (h : IsUnit (φ (germ H s x hx))) : Generates H s x hx := by
  let k := IsLocalRing.residue (O x)
  apply eval_generates θ (evalFrom k φ).localEval s hx
  exact (h.map k).ne_zero

def tensorLocal (e : H ≅ tensor C B) (s : Γ(C,U)) (t : Γ(B,U)) : Γ(H,U) :=
  e.inv.app U (sectionMap (prodPre (presheaf C) (presheaf B)) U (s ⊗ₜ[Γ(X,U)] t))

def tensorFunctional (e : H ≅ tensor C B) (σ : O x →+* Ω)
    (φ : stalk C x →ₗ[O x] O x) (ψ : stalk B x →ₗ[O x] O x) : LocalEval (presheaf H) σ :=
  localEvalComp ((evalFrom σ φ).localEval.mul (evalFrom σ ψ).localEval).extend.localEval e.hom

theorem tensor_local_eval (e : H ≅ tensor C B) (σ : O x →+* Ω)
    (φ : stalk C x →ₗ[O x] O x) (ψ : stalk B x →ₗ[O x] O x)
    (h : x ∈ U) (s : Γ(C,U)) (t : Γ(B,U)) :
    (tensorFunctional e σ φ ψ).eval U h (tensorLocal e s t) =
      σ (φ (germ C s x h)) * σ (ψ (germ B t x h)) := by
  let G := (evalFrom σ φ).localEval.mul (evalFrom σ ψ).localEval
  let q : Γ(tensor C B,U) := sectionMap (prodPre (presheaf C) (presheaf B)) U
    (s ⊗ₜ[Γ(X,U)] t)
  have he : e.hom.app U (e.inv.app U q) = q :=
    congrArg (fun j : tensor C B ⟶ tensor C B => j.app U q) e.inv_hom_id
  change G.extend.localEval.eval U h (e.hom.app U (e.inv.app U q)) = _
  rw [he]
  exact G.extend_germ U h (s ⊗ₜ[Γ(X,U)] t)

theorem tensor_generator (e : H ≅ tensor C B) (θ : StalkCoordinates H)
    (φ : StalkCoordinates C) (ψ : StalkCoordinates B)
    {s : Γ(C,U)} {t : Γ(B,U)} {h : x ∈ U}
    (hs : Generates C s x h) (ht : Generates B t x h) :
    Generates H (tensorLocal e s t) x h := by
  let k := IsLocalRing.residue (O x)
  apply eval_generates θ (tensorFunctional e k (φ x).toLinearMap (ψ x).toLinearMap)
  rw [tensor_local_eval]
  exact mul_ne_zero (((generate_test φ s h).mp hs).map k).ne_zero
    (((generate_test ψ t h).mp ht).map k).ne_zero

end RPH.LogForm
