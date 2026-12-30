module

public import RPH.LogBoundary
public import RPH.LogBase
public import Mathlib.AlgebraicGeometry.Noetherian

@[expose] public section


/-! A finite cover by affine opens on which the boundary, the parameter
line and the rational equation of the top form have common frames. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.Projection RPH.ModelHeight RPH.Laurent
open scoped Classical
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {K E Ω α : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    [Algebra K E] [Algebra E Ω] [Algebra K Ω]
    (F : ∀ y, LocalData V y) {x : α → E} (B : BaseSections V x)

def Coherent : Prop :=
  ∀ y : V.X, ∃ (U : V.X.Opens), y ∈ U ∧
    ∃ e : Ω, ∀ z ∈ U, ∃ u : (O z)ˣ, e = (F z).zeroEquation * (F z).embed u

structure FramedOpen where
  U : V.X.Opens
  [inhabited : Nonempty U]
  affine : IsAffineOpen U
  e : Ω
  d : Γ(V.X,U)
  a : Γ(B.H,U)
  he : ∀ z ∈ U, ∃ u : (O z)ˣ, e = (F z).zeroEquation * (F z).embed u
  hd : ∀ z (h : z ∈ U), idealAt V.D z = Ideal.span {V.X.presheaf.germ U z h d}
  ha : ∀ z hz, Generates B.H a z hz

theorem frame_at (setup : Setup) (h : Coherent F) (y : V.X) :
    ∃ W : FramedOpen F B, y ∈ W.U := by
  obtain ⟨U,hu,e,he⟩ := h y
  obtain ⟨D,hd,d,hD⟩ := boundary_frame V setup y
  obtain ⟨A,ha,a,hA⟩ := (setup.line V.X).frame B.H B.line y
  obtain ⟨W,hw,hy,hsub⟩ := exists_isAffineOpen_mem_and_subset (X := V.X)
    (x := y) (U := U ⊓ D ⊓ A) ⟨⟨hu,hd⟩,ha⟩
  let j : W ⟶ D := homOfLE (hsub.trans (inf_le_left.trans inf_le_right))
  let k : W ⟶ A := homOfLE (hsub.trans inf_le_right)
  have : Nonempty W := ⟨⟨y,hy⟩⟩
  refine ⟨⟨W,hw,e,V.X.presheaf.map j.op d,B.H.presheaf.map k.op a,
    fun z hz => he z (hsub hz).1.1,?_,?_⟩,hy⟩
  · intro z hz
    rw [V.X.presheaf.germ_res_apply]
    exact hD _ _
  · intro z hz
    unfold Generates
    have he : germ B.H (B.H.presheaf.map k.op a) z hz = germ B.H a z (k.le hz) :=
      B.H.presheaf.germ_res_apply k z hz a
    rw [he]
    exact hA _ _

theorem finite_frames (setup : Setup) (h : Coherent F) :
    ∃ s : Finset (FramedOpen F B), ∀ y : V.X, ∃ W ∈ s, y ∈ W.U := by
  have := QuasiCompact.compactSpace_of_compactSpace V.π
  let u := fun W : FramedOpen F B => (W.U : Set V.X)
  have hc : Set.univ ⊆ ⋃ W, u W := fun y _ => Set.mem_iUnion.mpr (frame_at F B setup h y)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover u (fun W => W.U.isOpen) hc
  refine ⟨s,fun y => ?_⟩
  obtain ⟨W,hw⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ y))
  obtain ⟨hW,h⟩ := Set.mem_iUnion.mp hw
  exact ⟨W,hW,h⟩

theorem frame_noetherian (W : FramedOpen F B) :
    IsNoetherianRing Γ(V.X,W.U) := by
  have := LocallyOfFiniteType.isLocallyNoetherian V.π
  exact IsLocallyNoetherian.component_noetherian ⟨W.U,W.affine⟩

end RPH.LogForm
