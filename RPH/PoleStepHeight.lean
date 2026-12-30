module

public import RPH.PoleStepCartier

@[expose] public section


/-! A model local height via the ideal at the centre of reduction.
On a Cartier chart this is minus the log absolute value of any
local equation. Only points off the divisor enter logarithms below. -/
noncomputable section
open Filter Topology NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.ModelHeight.Fibre RPH.Projection RPH.Laurent RPH.LogForm
open RPH.DivisorOrder RPH.Series
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

namespace Pole
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} {π : X ⟶ sp K}
    {N : Arithmetic π} {x : Pt π K} {v : FinitePlace K}
    {y : sp (Ov v.maximalIdeal) ⟶ N.Y} (hy : N.Extends x v y)

include hy in
theorem specializes : N.j (supp x.val) ⤳ supp y := by
  apply specializes_iff_forall_open.mpr
  intro U hU h
  exact (extension_lift N.j x.val v y hy ⟨U,hU⟩ h).choose

def centreEval : O (supp y) →+* K :=
  ((evalAt x.val).comp (N.j.stalkMap _).hom).comp
    (N.Y.presheaf.stalkSpecializes (specializes hy)).hom

theorem centre_germ (U : N.Y.Opens) (h : supp y ∈ U) (b : Γ(N.Y,U)) :
    centreEval hy (N.Y.presheaf.germ U _ h b) =
      evalAt x.val (N.j.stalkMap _ (N.Y.presheaf.germ U _
        ((specializes hy).mem_open U.isOpen h) b)) := by
  have he := N.Y.presheaf.germ_stalkSpecializes h (specializes hy)
  exact congrArg ((evalAt x.val).comp (N.j.stalkMap _).hom)
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) b)

theorem integral (a : O (supp y)) : v (centreEval hy a) ≤ 1 := by
  obtain ⟨U,h,b,rfl⟩ := N.Y.presheaf.exists_germ_eq a
  rw [centre_germ hy U h b]
  exact (extension_lift N.j x.val v y hy U h).choose_spec b

def size (A : N.Y.IdealSheafData) : ℝ :=
  sSup ((fun a => v (centreEval hy a)) '' (idealAt A (supp y) : Set _))

theorem size_eq (A : N.Y.IdealSheafData) (d : O (supp y))
    (hd : idealAt A (supp y) = Ideal.span {d}) :
    size hy A = v (centreEval hy d) := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨d,by rw [hd]; exact Ideal.subset_span rfl,rfl⟩,?_⟩
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp (hd ▸ (show a ∈ idealAt A (supp y) from ha))
  change v (centreEval hy (d*t)) ≤ _
  rw [map_mul,map_mul]
  exact mul_le_of_le_one_right (v.val.nonneg _) (integral hy t)

theorem size_le (A : N.Y.IdealSheafData) : size hy A ≤ 1 := by
  refine csSup_le ⟨_,0,Ideal.zero_mem _,rfl⟩ ?_
  rintro _ ⟨a,_,rfl⟩
  exact integral hy a

theorem le_size (A : N.Y.IdealSheafData) {a : O (supp y)}
    (ha : a ∈ idealAt A (supp y)) : v (centreEval hy a) ≤ size hy A := by
  refine le_csSup ?_ ⟨a,ha,rfl⟩
  refine ⟨1,?_⟩
  rintro _ ⟨b,_,rfl⟩
  exact integral hy b

variable [IsProper π] [AlgebraicGeometry.IsIntegral X]

def localHeight (setup : Setup) (A : N.Y.IdealSheafData)
    (x : Pt π K) (v : FinitePlace K) :=
  -Real.log (size (N.extension setup x v).choose_spec A)

theorem localHeight_eq (setup : Setup) (A : N.Y.IdealSheafData)
    (x : Pt π K) (v : FinitePlace K) :
    let h := (N.extension setup x v).choose_spec
    ∀ d : O (supp (N.extension setup x v).choose),
      idealAt A _ = Ideal.span {d} → localHeight setup A x v =
        -Real.log (v (centreEval h d)) := by
  intro h d hd
  exact congrArg (fun r => -Real.log r) (size_eq h A d hd)

end Pole
end RPH.ModelHeight
