module

public import RPH.ModelHeightAuxOpen
public import RPH.LogBranch

@[expose] public section


/-! Affine frames from the same generating family as the arithmetic
pole correction. This family is fixed before the pole orders are known. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.ModelHeight.Fibre RPH.Projection RPH.Laurent RPH.LogForm
open RPH.DivisorOrder RPH.Series
open scoped Classical
namespace RPH.ModelHeight.Cover
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper Family.ft
variable {K E Ω α : Type} [Field K] [NumberField K] [Field E] [Field Ω] [Fintype α]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    [Algebra K E] [Algebra E Ω] [Algebra K Ω]
    (M : Arithmetic V.π) (F : Family (V.i ≫ M.j) V.ι)
    (L : ∀ y, LocalData V y) (σ : V.X.functionField ≃+* Ω)

structure PoleChart where
  U : V.X.Opens
  [inhabited : Nonempty U]
  affine : IsAffineOpen U
  e : Ω
  δ : Γ(V.X,U)
  he : ∀ z ∈ U, ∃ u : (O z)ˣ, e = (L z).zeroEquation * (L z).embed u
  hd : ∀ z (h : z ∈ U), idealAt V.D z = Ideal.span {V.X.presheaf.germ U z h δ}
  B : V.Coefficients M F U (inField σ U)

attribute [local instance] PoleChart.inhabited

omit [Algebra K E] [Algebra E Ω] [Algebra K Ω] in
theorem field_mem (U : V.X.Opens) [Nonempty U] : supp V.fieldPoint ∈ U := by
  rw [Dimension.chart_generic V.i V.ι V.inj]
  exact ((genericPoint_spec V.X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)

variable (setup : Setup) (hσ : Compatible V σ) (hL : Coherent L)
include setup hσ hL

theorem pole_chart_at (y : V.X) : ∃ W : PoleChart M F L σ, y ∈ W.U := by
  obtain ⟨U,hy,e,he⟩ := hL y
  obtain ⟨D,hd,δ,hD⟩ := boundary_frame V setup y
  obtain ⟨A,ha,j,hA⟩ := V.choose_frame M F setup y
  obtain ⟨W,hw,h,hsub⟩ := exists_isAffineOpen_mem_and_subset (X := V.X)
    (x := y) (U := U ⊓ D ⊓ A) ⟨⟨hy,hd⟩,ha⟩
  let i : W ⟶ D := homOfLE (hsub.trans (inf_le_left.trans inf_le_right))
  have : Nonempty W := ⟨⟨y,h⟩⟩
  obtain ⟨B⟩ := V.coefficients M F W (inField σ W) setup (field_mem W)
    (RingHom.ext (hσ W _)) j (fun z hz => hA z (hsub hz).2)
  refine ⟨⟨W,hw,e,V.X.presheaf.map i.op δ,fun z hz => he z (hsub hz).1.1,?_,B⟩,h⟩
  intro z hz
  rw [V.X.presheaf.germ_res_apply]
  exact hD _ _

theorem pole_charts :
    ∃ T : Finset (PoleChart M F L σ), ∀ y : V.X, ∃ W ∈ T, y ∈ W.U := by
  have := QuasiCompact.compactSpace_of_compactSpace V.π
  let u := fun W : PoleChart M F L σ => (W.U : Set V.X)
  have hc : Set.univ ⊆ ⋃ W, u W := fun y _ =>
    Set.mem_iUnion.mpr (pole_chart_at M F L σ setup hσ hL y)
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover u (fun W => W.U.isOpen) hc
  refine ⟨T,fun y => ?_⟩
  obtain ⟨W,hw⟩ := Set.mem_iUnion.mp (hT (Set.mem_univ y))
  obtain ⟨hW,h⟩ := Set.mem_iUnion.mp hw
  exact ⟨W,hW,h⟩

omit setup hσ hL
variable {M F L σ} (W : PoleChart M F L σ) {x : α → E} (u : α → F.I)

def PoleChart.base : BaseForm K x → Γ(V.X,W.U) :=
  BaseForm.localValue (constants V W.U) (W.B.coeff ∘ u) (fun _ => W.B.coeff F.k)

theorem PoleChart.noetherian : IsNoetherianRing Γ(V.X,W.U) := by
  have := LocallyOfFiniteType.isLocallyNoetherian V.π
  exact IsLocallyNoetherian.component_noetherian ⟨W.U,W.affine⟩

variable [IsScalarTower E (RingOf E f.s l) Ω] [IsScalarTower K E Ω]

theorem PoleChart.denoms (hu : ∀ j : α, F.w (u j) = algebraMap E Ω (x j))
    (hcmp : Compatible V σ) (hρ : ρ = algebraMap K E)
    (hx : IntermediateField.adjoin K (Set.range x) = ⊤) :
    let _ := (inField σ W.U).toAlgebra
    Denominators Ω E (W.base (x := x) u) := by
  let _ := (inField σ W.U).toAlgebra
  refine denominators x hx (constants V W.U) (W.B.coeff ∘ u) (fun _ => W.B.coeff F.k)
    (fun c => (hcmp W.U (field_mem W.U) _).trans (constants_at_field W.U hρ _ c)) ?_
  intro i
  exact (W.B.ratio _).trans (congrArg (_ * ·) (hu i))

end RPH.ModelHeight.Cover
