module

public import RPH.BaseModelField

@[expose] public section


/-! Normalized homogeneous coordinates on any standard open of projective
space. Their logarithmic height is independent of the chosen pivot. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open MvPolynomial HomogeneousLocalization TopologicalSpace RPH.ModelHeight.Fibre
open scoped Classical
namespace RPH.ModelHeight.ProjectiveCoordinates
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] MvPolynomial.gradedAlgebra
variable {J : Type}

abbrev grade (J : Type) := homogeneousSubmodule J ℤ
abbrev chart (j : J) := Proj.basicOpen (grade J) (X j)

theorem mem_grade (j : J) : X j ∈ grade J 1 := isHomogeneous_X ℤ j

theorem affine (j : J) : IsAffineOpen (chart j) :=
  Proj.isAffineOpen_basicOpen (grade J) (X j) (isHomogeneous_X ℤ _) (by decide)

theorem cover (x : projectiveSpace J) : ∃ j : J, x ∈ chart j := by
  have h : Algebra.adjoin (grade J 0) (Set.range (X (R := ℤ) (σ := J))) = ⊤ := by
    apply eq_top_iff.mpr
    intro p _
    induction p using MvPolynomial.induction_on with
    | C z =>
      rw [show C z = (z : MvPolynomial J ℤ) from map_intCast (C : ℤ →+* MvPolynomial J ℤ) z]
      exact Subalgebra.intCast_mem _ _
    | add p q hp hq => exact add_mem (hp trivial) (hq trivial)
    | mul_X p i hp => exact mul_mem (hp trivial) (Algebra.subset_adjoin (Set.mem_range_self _))
  have hh := Proj.iSup_basicOpen_eq_top' (grade J) X (fun i => ⟨1,isHomogeneous_X ℤ _⟩) h
  exact Opens.mem_iSup.mp (hh.ge (show x ∈ (⊤ : (projectiveSpace J).Opens) from trivial))

def ratio (j i : J) : Away (grade J) (X j) :=
  Away.mk (grade J) (mem_grade j) 1 (X i) (by
    rw [one_smul]
    exact isHomogeneous_X ℤ _)

def coordinate (j i : J) : Γ(projectiveSpace J,chart j) :=
  Proj.awayToSection (grade J) (X j) (ratio j i)

theorem ratio_self (j : J) : ratio j j = 1 := by
  apply val_injective _
  rw [ratio,Away.val_mk,val_one,← Localization.mk_one,Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  use 1
  simp

theorem overlap (j k i : J) :
    awayMap (grade J) (mem_grade k)
        (show X j * X k = X j * X k from rfl) (ratio j i) =
      awayMap (grade J) (mem_grade k)
        (show X j * X k = X j * X k from rfl) (ratio j k) *
      awayMap (grade J) (mem_grade j) (mul_comm (X j) (X k)) (ratio k i) := by
  apply val_injective _
  simp only [ratio,val_mul,awayMap_mk,Away.val_mk,Localization.mk_mul]
  rw [Localization.mk_eq_mk_iff,Localization.r_iff_exists]
  use 1
  simp only [OneMemClass.coe_one,one_mul,Submonoid.coe_mul,pow_one]
  ring

theorem germ_ratio (j k i : J) {z : MvPolynomial J ℤ} (hz : z = X j * X k)
    (x : projectiveSpace J) (hx : x ∈ Proj.basicOpen (grade J) z) :
    (projectiveSpace J).presheaf.germ (chart j) x
      (Proj.basicOpen_mono _ _ _ ⟨_,hz⟩ hx) (coordinate j i) =
    (projectiveSpace J).presheaf.germ (Proj.basicOpen (grade J) z) x hx
      (Proj.awayToSection (grade J) z (awayMap (grade J) (mem_grade k) hz (ratio j i))) := by
  have he := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Proj.awayMap_awayToSection (grade J) (mem_grade k) hz)) (ratio j i)
  let t := homOfLE (Proj.basicOpen_mono (grade J) (X j) z ⟨_,hz⟩)
  exact ((projectiveSpace J).presheaf.germ_res_apply t x hx (coordinate j i)).symm.trans
    (congrArg ((projectiveSpace J).presheaf.germ _ x hx) he.symm)

variable {F : Type} [Field F] (p : sp F ⟶ projectiveSpace J)

def normalized (j : J) (hj : supp p ∈ chart j) (i : J) : F :=
  scalar (evalAt p) (chart j) hj (coordinate j i)

theorem pivot (j : J) (hj : supp p ∈ chart j) : normalized p j hj j = 1 := by
  rw [normalized,coordinate,ratio_self,map_one,map_one]

set_option maxHeartbeats 800000 in
theorem change (j k : J) (hj : supp p ∈ chart j) (hk : supp p ∈ chart k) (i : J) :
    normalized p j hj i = normalized p j hj k * normalized p k hk i := by
  have h : supp p ∈ Proj.basicOpen (grade J) (X j * X k) := by
    rw [Proj.basicOpen_mul]
    exact ⟨hj,hk⟩
  let e := (evalAt p).comp (((projectiveSpace J).presheaf.germ _ _ h).hom.comp
    (Proj.awayToSection (grade J) (X j * X k)).hom)
  have h₁ (a) : normalized p j hj a =
      e (awayMap (grade J) (mem_grade k) (show X j * X k = X j * X k from rfl) (ratio j a)) :=
    congrArg (evalAt p) (germ_ratio j k a rfl _ h)
  have h₂ (a) : normalized p k hk a =
      e (awayMap (grade J) (mem_grade j) (mul_comm (X j) (X k)) (ratio k a)) :=
    congrArg (evalAt p) (germ_ratio k j a (mul_comm (X j) (X k)) _ h)
  exact (h₁ i).trans (((congrArg e (overlap j k i)).trans (map_mul e _ _)).trans
    (congrArg₂ (· * ·) (h₁ k).symm (h₂ i).symm))

variable [NumberField F] [Finite J]

def height : ℝ :=
  Height.logHeight (normalized p (cover (supp p)).choose (cover (supp p)).choose_spec)

theorem height_eq (j : J) (hj : supp p ∈ chart j) :
    height p = Height.logHeight (normalized p j hj) := by
  let k := (cover (supp p)).choose
  have hk : supp p ∈ chart k := (cover (supp p)).choose_spec
  have hn : normalized p k hk j ≠ 0 := by
    intro h
    have he := change p k j hk hj k
    rw [pivot,h,zero_mul] at he
    exact one_ne_zero he
  have he : normalized p k hk = normalized p k hk j • normalized p j hj :=
    funext (change p k j hk hj)
  change Height.logHeight (normalized p k hk) = _
  rw [he,Height.logHeight_smul_eq_logHeight _ hn]

end RPH.ModelHeight.ProjectiveCoordinates
