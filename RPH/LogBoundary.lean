module

public import RPH.LogStalk

@[expose] public section


/-! Each local generator of the SNC boundary ideal on an affine open
generates precisely the prescribed ideal in every stalk of that open. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.Projection RPH.ModelHeight RPH.Laurent
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {X : Scheme.{0}} (D : X.IdealSheafData) {y : X}

theorem ideal_restrict (U W : X.affineOpens) (h : W ≤ U) (hy : y ∈ W.1) :
    (D.ideal W).map (X.presheaf.germ W.1 y hy).hom =
      (D.ideal U).map (X.presheaf.germ U.1 y (h hy)).hom := by
  rw [← D.map_ideal h,Ideal.map_map,← CommRingCat.hom_comp]
  erw [X.presheaf.germ_res]

theorem ideal_on_affine (U : X.affineOpens) (hy : y ∈ U.1) :
    idealAt D y = (D.ideal U).map (X.presheaf.germ U.1 y hy).hom := by
  apply le_antisymm
  · refine iSup₂_le fun V hv => ?_
    obtain ⟨W,ha,hw,h⟩ := exists_isAffineOpen_mem_and_subset (X := X)
      (U := U.1 ⊓ V.1) (x := y) ⟨hy,hv⟩
    let w : X.affineOpens := ⟨W,ha⟩
    have hu : w ≤ U := h.trans inf_le_left
    have hv' : w ≤ V := h.trans inf_le_right
    exact ((ideal_restrict D V w hv' hw).symm.trans (ideal_restrict D U w hu hw)).le
  exact le_iSup₂_of_le U hy le_rfl

variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} (V : Cover f P ρ η)

theorem boundary_frame (setup : Setup) (x : V.X) :
    ∃ U : V.X.Opens, x ∈ U ∧ ∃ d : Γ(V.X,U),
      ∀ y (h : y ∈ U), idealAt V.D y = Ideal.span {V.X.presheaf.germ U y h d} := by
  have H := (setup.variety V.π).log V.sm
  obtain ⟨U,hu,d,_,hd⟩ := (H.divisor V.D (H.snc V.D V.snc)).2.1 x
  refine ⟨U.1,hu,d,fun y h => ?_⟩
  rw [ideal_on_affine V.D U h,hd,Ideal.map_span,Set.image_singleton]

end RPH.LogForm
