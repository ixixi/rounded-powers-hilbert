module

public import RPH.BasePullPole
public import Mathlib.RingTheory.Localization.NumDen

@[expose] public section


/-! Denominator ideals of rational functions, including on arithmetic models.
Localization commutes with taking this ideal even when the map into the
field has a kernel. -/
noncomputable section
open Filter Topology NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.ModelHeight.Fibre RPH.Projection RPH.Laurent RPH.LogForm
open RPH.DivisorOrder RPH.Series
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

namespace Pole
variable {Ω R A : Type} [Field Ω] [CommRing R] [CommRing A]

def den (g : R →+* Ω) (η : Ω) : Ideal R :=
  let _ := g.toAlgebra
  polarIdeal η

theorem map_den [Algebra R A] (M : Submonoid R) [IsLocalization M A]
    (g : A →+* Ω) (η : Ω) :
    Ideal.map (algebraMap R A) (den (g.comp (algebraMap R A)) η) = den g η := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_) ?_
  · rintro a ⟨b,hb⟩
    exact ⟨algebraMap R A b,hb⟩
  rintro a ⟨b,hb⟩
  change g a * η = g b at hb
  obtain ⟨⟨r,s⟩,hr⟩ := IsLocalization.surj M a
  obtain ⟨⟨u,t⟩,hu⟩ := IsLocalization.surj M b
  let f := algebraMap R A
  change a * f s = f r at hr
  change b * f t = f u at hu
  have h : r * t.val ∈ den (g.comp f) η := by
    refine ⟨u * s.val,?_⟩
    change g (f (r * t.val)) * η = g (f (u * s.val))
    rw [map_mul f,map_mul f,← hr,← hu,map_mul,map_mul,map_mul,map_mul,← hb]
    ring
  apply (Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units A s)).mp
  rw [hr]
  apply (Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units A t)).mp
  change f r * f t ∈ _
  rw [← map_mul]
  exact Ideal.mem_map_of_mem _ h

theorem principal [IsDomain R] [UniqueFactorizationMonoid R] (g : R →+* Ω)
    (hg : let _ := g.toAlgebra
          IsFractionRing R Ω) (η : Ω) :
    ∃ d : R, d ≠ 0 ∧ den g η = Ideal.span {d} := by
  let _ := g.toAlgebra
  have : IsFractionRing R Ω := hg
  let d := IsFractionRing.den R η
  let n := IsFractionRing.num R η
  have h : g d * η = g n := by
    rw [mul_comm]
    exact (IsFractionRing.num_mul_den_eq_num_iff_eq (A := R)).mpr rfl
  refine ⟨d,nonZeroDivisors.ne_zero d.property,le_antisymm ?_
    ((Ideal.span_singleton_le_iff_mem _).mpr ⟨n,h⟩)⟩
  rintro a ⟨b,hb⟩
  change g a * η = g b at hb
  rw [Ideal.mem_span_singleton]
  apply (IsFractionRing.num_den_reduced R η).symm.dvd_of_dvd_mul_right
  refine ⟨b,IsFractionRing.injective R Ω ?_⟩
  change g (a*n) = g (d*b)
  rw [map_mul,map_mul,← h,← hb]
  ring

variable {Y : Scheme.{0}} (p : sp Ω ⟶ Y) (η : Ω)

/-- Off the closure of the field point there is no pole condition. -/
def affine (U : Y.affineOpens) : Ideal Γ(Y,U.1) :=
  if h : supp p ∈ U.1 then den (scalar (evalAt p) U.1 h) η else ⊤

set_option maxHeartbeats 800000 in
theorem restrict (U : Y.affineOpens) (f : Γ(Y,U.1)) :
    (affine p η U).map (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom =
      affine p η (Y.affineBasicOpen f) := by
  have hf := U.2.isLocalization_basicOpen f
  let g := (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom
  by_cases h : supp p ∈ U.1
  · rw [affine,dite_eq_left h,affine]
    by_cases h' : supp p ∈ (Y.affineBasicOpen f).1
    · rw [dite_eq_left h']
      let t := scalar (evalAt p) (Y.basicOpen f) h'
      have he : scalar (evalAt p) U.1 h = t.comp g := by
        ext a
        change evalAt p _ = evalAt p (Y.presheaf.germ _ _ h' (g a))
        exact congrArg (evalAt p) (Y.presheaf.germ_res_apply (homOfLE (Y.basicOpen_le f)) _ h' a).symm
      rw [he]
      exact map_den (.powers f) t η
    rw [dite_eq_right h']
    refine Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ (show f ∈ den (scalar (evalAt p) U.1 h) η from ?_)) ?_
    rotate_left
    · exact Y.toRingedSpace.isUnit_res_basicOpen f
    have hz : scalar (evalAt p) U.1 h f = 0 := by
      by_contra hn
      exact h' ((Y.mem_basicOpen f _ h).mpr (isUnit_of_map_unit (evalAt p) _
        (isUnit_iff_ne_zero.mpr hn)))
    refine ⟨0,?_⟩
    change scalar (evalAt p) U.1 h f * η = scalar (evalAt p) U.1 h 0
    rw [hz,zero_mul,map_zero]
  have h' : supp p ∉ (Y.affineBasicOpen f).1 := fun hh => h (Y.basicOpen_le f hh)
  rw [affine,dite_eq_right h,affine,dite_eq_right h',Ideal.map_top]
  rfl

def sheaf : Y.IdealSheafData where
  ideal := affine p η
  map_ideal_basicOpen := restrict p η

end Pole
end RPH.ModelHeight
