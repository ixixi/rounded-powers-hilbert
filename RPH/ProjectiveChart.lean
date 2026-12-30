module

public import RPH.ProjectiveLine
public import Mathlib.Algebra.MvPolynomial.Equiv

@[expose] public section


/-! The standard open X₀ ≠ 0 in projective space over the integers.
The coordinates are Xᵢ/X₀, so the chart works integrally, including
at primes of the base. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization
namespace RPH.ProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra
variable (d : ℕ)

abbrev Coord := MvPolynomial (Fin d) ℤ
abbrev pivot : Forms d := X 0
abbrev ChartRing := Away (grade d) (pivot d)
abbrev Loc := Localization.Away (pivot d)

theorem pivot_mem : pivot d ∈ grade d 1 := isHomogeneous_X ℤ _

/-- Scaling all the variables scales a homogeneous form by the
appropriate power, also with values in a localization. -/
theorem scale {S : Type} [CommRing S] (g h : Forms d →+* S) (u : S)
    (hx : ∀ i, g (X i) = u * h (X i)) {n : ℕ} {P : Forms d} (hp : P ∈ grade d n) :
    g P = u ^ n * h P := by
  have hc (r : ℤ) : g (C r) = h (C r) :=
    DFunLike.congr_fun (RingHom.ext_int (g.comp C) (h.comp C)) r
  rw [P.as_sum,map_sum,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd : m.degree = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact (mem_homogeneousSubmodule _ _ |>.mp hp) (MvPolynomial.mem_support_iff.mp hm)
  simp only [monomial_eq,Finsupp.prod,map_mul,map_prod,map_pow,hx,mul_pow,
    Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,← Finsupp.degree_apply,hd,hc]
  ring

def dehom : Forms d →+* Coord d :=
  eval₂Hom C (Fin.cases 1 X)

theorem dehom_pivot : dehom d (pivot d) = 1 := by
  rw [dehom,pivot,eval₂Hom_X']
  rfl

def evaluate : ChartRing d →+* Coord d :=
  (IsLocalization.Away.lift (S := Loc d) (g := dehom d) (pivot d)
    ((dehom_pivot d).symm ▸ isUnit_one)).comp (algebraMap _ _)

theorem multiply (n : ℕ) (P : Forms d) (hp : P ∈ grade d (n • 1)) :
    algebraMap (Forms d) (Loc d) (pivot d) ^ n *
      (Away.mk (grade d) (pivot_mem d) n P hp).val = algebraMap (Forms d) (Loc d) P := by
  rw [← map_pow,Away.val_mk,Localization.mk_eq_mk']
  exact IsLocalization.mk'_spec' (Loc d) P
    (⟨pivot d ^ n, n, rfl⟩ : Submonoid.powers (pivot d))

theorem evaluate_mk (n : ℕ) (P : Forms d) (hp : P ∈ grade d (n • 1)) :
    evaluate d (Away.mk (grade d) (pivot_mem d) n P hp) = dehom d P := by
  let L := IsLocalization.Away.lift (S := Loc d) (g := dehom d) (pivot d)
    (show IsUnit (dehom d (pivot d)) by rw [dehom_pivot]; exact isUnit_one)
  have h := congrArg L (multiply d n P hp)
  simp only [L,map_mul,map_pow,IsLocalization.Away.lift_eq,dehom_pivot,one_pow,one_mul] at h
  exact h

def ratio (i : Fin d) : ChartRing d :=
  Away.mk (grade d) (pivot_mem d) 1 (X i.succ) (by
    rw [one_smul]
    exact isHomogeneous_X ℤ _)

def insert : Coord d →+* ChartRing d := eval₂Hom (Int.castRingHom _) (ratio d)

theorem evaluate_insert : (evaluate d).comp (insert d) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext' (RingHom.ext_int _ _)
  intro i
  rw [RingHom.comp_apply,insert,eval₂Hom_X',ratio,evaluate_mk,dehom,eval₂Hom_X']
  rfl

theorem insert_evaluate : (insert d).comp (evaluate d) = RingHom.id _ := by
  let h := (algebraMap (ChartRing d) (Loc d)).comp ((insert d).comp (dehom d))
  have hx (i : Fin (d+1)) : algebraMap (Forms d) (Loc d) (X i) =
      algebraMap (Forms d) (Loc d) (pivot d) * h (X i) := by
    induction i using Fin.cases with
    | zero =>
      rw [show h (X 0) = 1 by
        change algebraMap (ChartRing d) (Loc d) (insert d (dehom d (pivot d))) = _
        rw [dehom_pivot,map_one,map_one],mul_one]
    | succ i =>
      have hi : X i.succ ∈ grade d (1 • (1 : ℕ)) := by
        rw [one_smul]
        exact isHomogeneous_X ℤ _
      have hm := multiply d 1 _ hi
      rw [pow_one] at hm
      simp only [h,RingHom.comp_apply,dehom,eval₂Hom_X',Fin.cases_succ,insert,
        HomogeneousLocalization.algebraMap_apply,ratio]
      exact hm.symm
  apply RingHom.ext
  intro t
  obtain ⟨n,P,hp,rfl⟩ := Away.mk_surjective (grade d) (pivot_mem d) t
  rw [RingHom.comp_apply,evaluate_mk,RingHom.id_apply]
  apply val_injective _
  apply ((IsLocalization.Away.algebraMap_isUnit (S := Loc d) (pivot d)).pow n).mul_left_cancel
  rw [multiply]
  have hp' : P ∈ grade d n := by simpa using hp
  exact (scale d _ h _ hx hp').symm

def affineIso : Spec (.of (Coord d)) ≅ Spec (.of (ChartRing d)) :=
  Scheme.Spec.mapIso
    (RingEquiv.ofRingHom (evaluate d) (insert d) (evaluate_insert d) (insert_evaluate d)).toCommRingCatIso.op

def standard : Spec (.of (Coord d)) ⟶ space d :=
  (affineIso d).hom ≫ Proj.awayι (grade d) (pivot d) (pivot_mem d) (by decide)

theorem standard_open : IsOpenImmersion (standard d) := by
  unfold standard
  infer_instance

attribute [local instance] standard_open

theorem standard_range :
    (standard d).opensRange = Proj.basicOpen (grade d) (pivot d) := by
  unfold standard
  exact (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (Proj.opensRange_awayι ..)

def unary : Spec (.of (Polynomial ℤ)) ≅ Spec (.of (Coord 1)) :=
  Scheme.Spec.mapIso (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1)).toRingEquiv.toCommRingCatIso.op

def chart : Spec (.of (Polynomial ℤ)) ⟶ line := unary.hom ≫ standard 1

theorem chart_open : IsOpenImmersion chart := by
  have := standard_open 1
  unfold chart
  infer_instance

attribute [local instance] chart_open

theorem chart_range : chart.opensRange = Proj.basicOpen (grade 1) (pivot 1) := by
  have := standard_open 1
  unfold chart
  exact (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (standard_range 1)

end RPH.ProjectiveLine
