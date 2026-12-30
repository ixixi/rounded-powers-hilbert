module

public import RPH.ProjectiveTransition
public import RPH.HeightBigGluePencil

@[expose] public section


/-! The affine coordinates on the two standard opens of the projective
line over the integers are reciprocal on the intersection. -/
noncomputable section
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open MvPolynomial HomogeneousLocalization TopologicalSpace
open scoped Classical
namespace RPH.ProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev openZero := Proj.basicOpen (grade 1) (pivot 1)
abbrev openOne := Proj.basicOpen (grade 1) other

theorem cover_coordinates (x : line) : x ∈ openZero ∨ x ∈ openOne := by
  have h : Algebra.adjoin (grade 1 0) (Set.range (X (R := ℤ) (σ := Fin 2))) = ⊤ := by
    apply eq_top_iff.mpr
    intro p _
    induction p using MvPolynomial.induction_on with
    | C z =>
      rw [show C z = (z : Forms 1) from map_intCast (C : ℤ →+* Forms 1) z]
      exact Subalgebra.intCast_mem _ _
    | add p q hp hq => exact add_mem (hp trivial) (hq trivial)
    | mul_X p i hp => exact mul_mem (hp trivial) (Algebra.subset_adjoin (Set.mem_range_self _))
  have hh := Proj.iSup_basicOpen_eq_top' (grade 1) X (fun i => ⟨1,isHomogeneous_X ℤ _⟩) h
  obtain ⟨j,hj⟩ := Opens.mem_iSup.mp (hh.ge (show x ∈ (⊤ : line.Opens) from trivial))
  fin_cases j
  · exact Or.inl hj
  · exact Or.inr hj

def oppositeRatio : Away (grade 1) other :=
  Away.mk (grade 1) other_mem 1 (pivot 1) (by rw [one_smul]; exact pivot_mem 1)

def coordZero : Γ(line,openZero) := Proj.awayToSection (grade 1) (pivot 1) (ratio 1 0)
def coordOne : Γ(line,openOne) := Proj.awayToSection (grade 1) other oppositeRatio

theorem ratio_inverse :
    awayMap (grade 1) other_mem (show pivot 1 * other = pivot 1 * other from rfl) (ratio 1 0) *
      awayMap (grade 1) (pivot_mem 1) (mul_comm (pivot 1) other) oppositeRatio = 1 := by
  ext
  simp only [ratio,oppositeRatio,val_mul,val_one,awayMap_mk,Away.val_mk,Localization.mk_mul]
  rw [← Localization.mk_one,Localization.mk_eq_mk_iff,Localization.r_iff_exists]
  use 1
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, mul_one,pow_one]
  change (other * other) * (pivot 1 * pivot 1) = _
  ring

theorem germ_ratio {f g z : Forms 1} (hg : g ∈ grade 1 1) (hz : z = f * g)
    (r : Away (grade 1) f) (x : line) (hx : x ∈ Proj.basicOpen (grade 1) z) :
    line.presheaf.germ (Proj.basicOpen (grade 1) f) x
      (Proj.basicOpen_mono _ _ _ ⟨_,hz⟩ hx) (Proj.awayToSection (grade 1) f r) =
    line.presheaf.germ (Proj.basicOpen (grade 1) z) x hx
      (Proj.awayToSection (grade 1) z (awayMap (grade 1) hg hz r)) := by
  have he := DFunLike.congr_fun
    (congrArg CommRingCat.Hom.hom (Proj.awayMap_awayToSection (grade 1) hg hz)) r
  let i := homOfLE (Proj.basicOpen_mono (grade 1) f z ⟨_,hz⟩)
  exact (line.presheaf.germ_res_apply i x hx (Proj.awayToSection (grade 1) f r)).symm.trans
    (congrArg (line.presheaf.germ _ x hx) he.symm)

theorem coord_inverse (x : line) (hx : x ∈ openZero) (hy : x ∈ openOne) :
    line.presheaf.germ openZero x hx coordZero * line.presheaf.germ openOne x hy coordOne = 1 := by
  have h : x ∈ Proj.basicOpen (grade 1) (pivot 1 * other) := by
    rw [Proj.basicOpen_mul]
    exact ⟨hx,hy⟩
  unfold coordZero coordOne
  erw [germ_ratio other_mem rfl (ratio 1 0) x h,
    germ_ratio (pivot_mem 1) (mul_comm (pivot 1) other) oppositeRatio x h,
    ← map_mul,← map_mul,ratio_inverse,map_one]


theorem first_ratio : first (ratio 1 0) = Polynomial.X := by
  rw [first,RingHom.comp_apply,ratio,evaluate_mk,dehom,eval₂Hom_X',Fin.cases_succ]
  exact MvPolynomial.eval₂_X _ _ _

theorem chart_in_zero : ⊤ ≤ chart ⁻¹ᵁ openZero := by
  intro x _
  change chart x ∈ Proj.basicOpen (grade 1) (pivot 1)
  rw [← chart_range]
  exact Set.mem_range_self x

set_option maxHeartbeats 500000 in
theorem chart_map (h : ⊤ ≤ chart ⁻¹ᵁ openZero) :
    Proj.awayToSection (grade 1) (pivot 1) ≫ chart.appLE openZero ⊤ h =
      CommRingCat.ofHom first ≫ (Scheme.ΓSpecIso (.of (Polynomial ℤ))).inv := by
  let e := Proj.basicOpenIsoSpec (grade 1) (pivot 1) (pivot_mem 1) (by decide)
  let j := Spec.map (CommRingCat.ofHom first)
  let g := Proj.awayToSection (grade 1) (pivot 1)
  have he : e.hom.appTop =
      (Scheme.ΓSpecIso (.of (ChartRing 1))).hom ≫ g ≫ openZero.topIso.inv :=
    Proj.basicOpenToSpec_app_top _ _
  have hi : g ≫ openZero.topIso.inv ≫ e.inv.appTop =
      (Scheme.ΓSpecIso (.of (ChartRing 1))).inv := by
    apply (cancel_epi (Scheme.ΓSpecIso (.of (ChartRing 1))).hom).mp
    rw [Iso.hom_inv_id,← Category.assoc,← Category.assoc,Category.assoc _ g,← he,
      ← Scheme.Hom.comp_appTop,e.inv_hom_id]
    rfl
  have hj : chart.appLE openZero ⊤ h = openZero.topIso.inv ≫ e.inv.appTop ≫ j.appTop := by
    have hc : chart = (j ≫ e.inv) ≫ openZero.ι := by
      rw [chart_eq,Category.assoc]
      rfl
    revert h
    rw [hc]
    intro h
    have he' : ⊤ ≤ openZero.ι ⁻¹ᵁ openZero := fun x _ => x.property
    rw [← Scheme.Hom.appLE_comp_appLE (j ≫ e.inv) openZero.ι openZero ⊤ ⊤ he' (by simp),
      Scheme.Opens.ι_appLE]
    have htop : (j ≫ e.inv).appLE ⊤ ⊤ (by simp) = (j ≫ e.inv).appTop := by
      simp [Scheme.Hom.appLE,Scheme.Hom.appTop]
    rw [htop,Scheme.Hom.comp_appTop,Scheme.Opens.topIso_inv]
    rfl
  rw [hj,← Category.assoc,← Category.assoc,Category.assoc _ openZero.topIso.inv,hi,
    Scheme.ΓSpecIso_inv_naturality]

theorem coord_chart (x : sp (Polynomial ℤ)) :
    ∃ hx : chart x ∈ openZero, chart.stalkMap x (line.presheaf.germ openZero (chart x) hx coordZero) =
      (sp (Polynomial ℤ)).presheaf.germ ⊤ x trivial
        ((Scheme.ΓSpecIso (.of (Polynomial ℤ))).inv Polynomial.X) := by
  refine ⟨chart_in_zero (show x ∈ (⊤ : (sp (Polynomial ℤ)).Opens) from trivial),?_⟩
  have he : chart.appLE openZero ⊤ chart_in_zero coordZero =
      (Scheme.ΓSpecIso (.of (Polynomial ℤ))).inv Polynomial.X :=
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (chart_map chart_in_zero)) (ratio 1 0)).trans
      (congrArg (Scheme.ΓSpecIso (.of (Polynomial ℤ))).inv (first_ratio))
  erw [← he,Scheme.Hom.appLE,ConcreteCategory.comp_apply,
    TopCat.Presheaf.germ_res_apply]
  exact chart.germ_stalkMap_apply _ _ _ _

theorem pencil : Nonempty RPH.ModelHeight.Pencil :=
  RPH.ModelHeight.pencil_of_charts
    ⟨openZero,openOne,coordZero,coordOne,cover_coordinates,coord_inverse,coord_chart⟩

end RPH.ProjectiveLine
