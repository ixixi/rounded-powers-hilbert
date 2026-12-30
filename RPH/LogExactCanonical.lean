module

public import RPH.LogExactStalk
public import RPH.LogExactTensor

@[expose] public section


/-! A canonical section attached to an exact integral frame generates
the canonical line at the given point. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta Module
open RPH.Projection RPH.ModelHeight RPH.Laurent RPH.Series RPH.ModelHeight.Fibre
open RPH.ModelHeight.Cover KaehlerDifferential
open scoped Classical
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {K E Ω ι : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    {σ : V.X.functionField ≃+* Ω} (hσ : Compatible V σ)
    [Algebra K E] [Algebra E Ω] [Algebra K Ω] [IsScalarTower K E Ω]
    [IsScalarTower E (RingOf E f.s l) Ω] (hρ : ρ = algebraMap K E)
    [Fintype ι] [DecidableEq ι] {n : ℕ}
    {C : V.X.Modules} (setup : Setup)

def ExactCanonicalValues (σ : V.X.functionField ≃+* Ω)
    (b : Basis ι Ω (KaehlerDifferential K Ω))
    (φ : stalk C (supp V.fieldPoint) →ₗ[O (supp V.fieldPoint)] O (supp V.fieldPoint)) : Prop :=
  ∀ (y : V.X) (U : V.X.Opens), y ∈ U →
    ∀ (A : Basis ι Ω (KaehlerDifferential K Ω)), DifferentialFrame (fromStalk σ y).range A →
    ∃ (W : V.X.Opens) (_ : Nonempty W) (h : y ∈ W) (_ : W ⟶ U) (t : Γ(C,W)),
      Generates C t y h ∧ evalAt V.fieldPoint (φ (germ C t _ (field_mem W))) = b.det A

include hσ hρ setup in
set_option maxHeartbeats 1000000 in
theorem canonical_generators (hc : Canonical V.π C) (b₀ : Basis ι Ω (KaehlerDifferential K Ω)) :
    ∃ (b : Basis ι Ω (KaehlerDifferential K Ω))
      (φ : stalk C (supp V.fieldPoint) →ₗ[O (supp V.fieldPoint)] O (supp V.fieldPoint)),
      ExactCanonicalValues σ b φ := by
  obtain ⟨hC,n,M,⟨d,hd⟩,hf,hw⟩ := hc
  obtain ⟨θ⟩ := (setup.line V.X).coords C hC
  have basis_at (z : V.X) : Nonempty (Basis (Fin n) (O z) (stalk M z)) := by
    obtain ⟨U,hu,s,h⟩ := hf z
    exact ⟨(h z hu).choose⟩
  choose a b hb he using fun y => exact_stalk hσ hρ b₀ d hd y (basis_at y).some
  obtain ⟨w,t,ht⟩ := sheaf_determinant hw a
  let x := supp V.fieldPoint
  let e := (b x).indexEquiv b₀
  refine ⟨(b x).reindex e,t x,fun y U hy A hA => ?_⟩
  have hh (i) : ∃ r : O y, A i = D K Ω (fromStalk σ y r) := by
    obtain ⟨z,⟨r,rfl⟩,he⟩ := hA.2 i
    exact ⟨r,he⟩
  choose r hr using hh
  obtain ⟨W,hw,j,s,hs⟩ := simultaneous y r U hy
  have : Nonempty W := ⟨⟨_,hw⟩⟩
  let m : Fin n → Γ(M,W) := fun i => d.d (s (e i))
  let q := w.app W m
  have eq (z : V.X) (h : z ∈ W) :
      fromStalk σ z (t z (germ C q z h)) = ((b z).reindex e).det A := by
    have h' : D K Ω ∘ inField σ W ∘ (s ∘ e) = A ∘ e := by
      funext i
      change D K Ω (inField σ W (s (e i))) = A (e i)
      rw [hr,← hs,fromStalk_germ]
    rw [Basis.det_reindex,← h']
    exact (congrArg (fromStalk σ z) (ht W ⟨z,h⟩ m)).trans (he z W h (s ∘ e))
  refine ⟨W,this,hw,j,q,?_,?_⟩
  · apply generates_unit θ (t y) q hw
    have hh : DifferentialFrame (fromStalk σ y).range ((b y).reindex e) := by
      constructor
      · intro z hz i
        change ((b y).reindex e).repr (D K Ω z) i ∈ _
        rw [Basis.repr_reindex_apply]
        exact (hb y).1 _ hz _
      intro i
      rw [Basis.reindex_apply]
      exact (hb y).2 _
    let _ := (fromStalk σ y).toAlgebra
    have := fraction_stalk σ y
    exact det_local_unit (IsFractionRing.injective _ _) hh hA (eq y hw)
  have hx : evalAt V.fieldPoint = fromStalk σ x := by
    apply RingHom.ext
    intro z
    obtain ⟨V,hV,a,rfl⟩ := V.X.presheaf.exists_germ_eq z
    have : Nonempty V := ⟨⟨_,hV⟩⟩
    rw [fromStalk_germ]
    exact (hσ V hV a).symm
  rw [hx]
  exact eq x (field_mem W)

end RPH.LogForm
