module

public import RPH.LogCanonical

@[expose] public section


/-! Ratios at the generic point computed by local coordinates and
simultaneous representatives for finitely many exact differentials. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta Module Filter Topology
open RPH.Projection RPH.ModelHeight RPH.Laurent RPH.Series RPH.ModelHeight.Fibre
open RPH.ModelHeight.Cover KaehlerDifferential
open scoped Classical
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper

theorem simultaneous {X : Scheme.{0}} {ι : Type} [Finite ι] (y : X)
    (v : ι → O y) (U : X.Opens) (hy : y ∈ U) :
    ∃ (W : X.Opens) (h : y ∈ W) (_ : W ⟶ U) (s : ι → Γ(X,W)),
      ∀ i, X.presheaf.germ W y h (s i) = v i := by
  choose A hyA r hr using fun i => X.presheaf.exists_germ_eq (v i)
  have H : ∀ᶠ z in 𝓝 y, z ∈ U ∧ ∀ i, z ∈ A i :=
    Filter.Eventually.and (U.isOpen.mem_nhds hy)
      (eventually_all.mpr fun i => (A i).isOpen.mem_nhds (hyA i))
  obtain ⟨W,he,ho,hy⟩ := mem_nhds_iff.mp H
  let Z : X.Opens := ⟨W,ho⟩
  let j := fun i => homOfLE (show Z ≤ A i from fun z hz => (he hz).2 i)
  refine ⟨Z,hy,homOfLE (fun z hz => (he hz).1),fun i => X.presheaf.map (j i).op (r i),fun i => ?_⟩
  exact (X.presheaf.germ_res_apply (j i) y hy (r i)).trans (hr i)

variable {K E Ω ι : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    {H : V.X.Modules} {σ : V.X.functionField ≃+* Ω} (hσ : Compatible V σ)

include hσ in
theorem section_at (θ : StalkCoordinates H) (y : V.X) {U W : V.X.Opens} [Nonempty U] [Nonempty W]
    (t : Γ(H,U)) (s : Γ(H,W)) (hy : y ∈ U) (hw : y ∈ W) (ht : Generates H t y hy) :
    ∃ a : O y, germ H s y hw = a • germ H t y hy ∧
      value θ s V.fieldPoint (field_mem W) =
        fromStalk σ y a * value θ t V.fieldPoint (field_mem U) := by
  obtain ⟨Z,hZ,i,j,r,he⟩ := section_multiple t s y hy hw ht
  have : Nonempty Z := ⟨⟨_,hZ⟩⟩
  have h (z : V.X) (hz : z ∈ Z) :
      germ H s z (j.le hz) = V.X.presheaf.germ Z z hz r • germ H t z (i.le hz) := by
    have h₁ := congrArg (H.presheaf.germ Z z hz) he
    erw [H.presheaf.germ_res_apply] at h₁
    exact h₁.trans (((presheaf H).germ_smul z Z hz r _).trans
      (congrArg (V.X.presheaf.germ Z z hz r • ·) (H.presheaf.germ_res_apply i z hz t)))
  refine ⟨V.X.presheaf.germ Z y hZ r,h y hZ,?_⟩
  rw [fromStalk_germ]
  have eq : inField σ Z r = scalar (evalAt V.fieldPoint) Z (field_mem Z) r := hσ Z _ _
  rw [eq]
  change evalAt V.fieldPoint (θ _ (germ H s _ (field_mem W))) = _
  rw [h _ (field_mem Z),map_smul,smul_eq_mul,map_mul]
  rfl

variable [Algebra K Ω] [Fintype ι] [DecidableEq ι]

theorem exact_section {b : Basis ι Ω (KaehlerDifferential K Ω)}
    {φ : stalk H (supp V.fieldPoint) →ₗ[O (supp V.fieldPoint)] O (supp V.fieldPoint)}
    (hc : CanonicalValues σ b φ) (y : V.X) {U : V.X.Opens} (hy : y ∈ U)
    (B : Basis ι Ω (KaehlerDifferential K Ω)) (hB : DifferentialFrame (fromStalk σ y).range B) :
    ∃ (W : V.X.Opens) (_ : Nonempty W) (_ : y ∈ W) (_ : W ⟶ U) (t : Γ(H,W)),
      evalAt V.fieldPoint (φ (germ H t _ (field_mem W))) = b.det B := by
  have h (i) : ∃ x : O y, B i = D K Ω (fromStalk σ y x) := by
    obtain ⟨z,⟨x,rfl⟩,he⟩ := hB.2 i
    exact ⟨x,he⟩
  choose x hx using h
  obtain ⟨W,hw,j,r,hr⟩ := simultaneous y x U hy
  have : Nonempty W := ⟨⟨_,hw⟩⟩
  obtain ⟨s,hs⟩ := hc W r
  refine ⟨W,this,hw,j,s,hs.trans (congrArg b.det ?_)⟩
  funext i
  rw [hx,← hr]
  exact congrArg (D K Ω) (fromStalk_germ σ hw (r i)).symm

end RPH.LogForm
