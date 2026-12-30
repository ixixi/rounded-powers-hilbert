module

public import RPH.ModelHeightLift
public import RPH.ModelHeightCentre
public import RPH.LogBoundary

@[expose] public section


/-! Integral values at the reduction in a prescribed affine frame.
The boundary equation is a unit wherever the centre lies in the interior. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.ModelHeight.Fibre Topology TopologicalSpace
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} {π : X ⟶ sp K}
    {U : X.Opens} {x : X}

theorem boundary_unit (B : X.IdealSheafData) (a : Γ(X,U)) (hx : x ∈ U)
    (he : idealAt B x = Ideal.span {X.presheaf.germ U x hx a}) (h : x ∉ B.support) :
    IsUnit (X.presheaf.germ U x hx a) := by
  rw [Scheme.IdealSheafData.mem_support_iff] at h
  simp only [Scheme.mem_zeroLocus_iff] at h
  push Not at h
  obtain ⟨W,b,hb,hx'⟩ := h
  have hw := X.basicOpen_le b hx'
  have hu := (X.mem_basicOpen b x hw).mp hx'
  have hi : X.presheaf.germ W.1 x hw b ∈ idealAt B x := by
    rw [LogForm.ideal_on_affine B W hw]
    exact Ideal.mem_map_of_mem _ hb
  exact Ideal.span_singleton_eq_top.mp (he.symm.trans (Ideal.eq_top_of_isUnit_mem _ hi hu))

namespace Arithmetic
variable (M : Arithmetic π)

theorem integral_near (hx : x ∈ U) (a : Γ(X,U)) :
    ∃ W : M.Y.Opens, M.j x ∈ W ∧
      ∀ (p : Pt π K) (v : FinitePlace K) (y : sp (Ov v.maximalIdeal) ⟶ M.Y),
        M.Extends p v y → supp y ∈ W →
        ∃ h : supp p.val ∈ U, v (scalar (evalAt p.val) U h a) ≤ 1 := by
  have := M.preimmersion
  obtain ⟨W,hW,h,b,hb⟩ := lift_open M.j hx a
  refine ⟨W,hW,fun p v y hy h' => ?_⟩
  obtain ⟨hp,ht⟩ := extension_lift M.j p.val v y hy W h'
  refine ⟨h hp,?_⟩
  change v (evalAt p.val (X.presheaf.germ U _ (h hp) a)) ≤ 1
  rw [← hb _ hp]
  exact ht b

theorem unit_near (hx : x ∈ U) (a : Γ(X,U)) (ha : IsUnit (X.presheaf.germ U x hx a)) :
    ∃ W : M.Y.Opens, M.j x ∈ W ∧
      ∀ (p : Pt π K) (v : FinitePlace K) (y : sp (Ov v.maximalIdeal) ⟶ M.Y),
        M.Extends p v y → supp y ∈ W →
        ∃ h : supp p.val ∈ U, v (scalar (evalAt p.val) U h a) = 1 := by
  let D := X.basicOpen a
  let j : D ⟶ U := homOfLE (X.basicOpen_le a)
  have hD : x ∈ D := (X.mem_basicOpen a x hx).mpr ha
  have hu : IsUnit (X.presheaf.map j.op a) := X.toRingedSpace.isUnit_res_basicOpen a
  obtain ⟨b,hb⟩ := hu.exists_right_inv
  obtain ⟨W,hW,hw⟩ := M.integral_near hx a
  obtain ⟨T,hT,ht⟩ := M.integral_near hD b
  refine ⟨W ⊓ T,⟨hW,hT⟩,fun p v y hy h' => ?_⟩
  obtain ⟨hp,hp'⟩ := hw p v y hy h'.1
  obtain ⟨hq,hq'⟩ := ht p v y hy h'.2
  refine ⟨hp,le_antisymm hp' ?_⟩
  have he : scalar (evalAt p.val) U hp a * scalar (evalAt p.val) D hq b = 1 := by
    have hv := congrArg (scalar (evalAt p.val) D hq) hb
    rw [map_mul,map_one] at hv
    change evalAt p.val (X.presheaf.germ D _ hq (X.presheaf.map j.op a)) * _ = 1 at hv
    rw [X.presheaf.germ_res_apply] at hv
    exact hv
  have hm := congrArg v.val he
  rw [map_mul,map_one] at hm
  exact hm.ge.trans (mul_le_of_le_one_right (v.val.nonneg _) hq')

end Arithmetic
end RPH.ModelHeight
