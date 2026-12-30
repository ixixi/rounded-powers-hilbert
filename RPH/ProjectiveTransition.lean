module

public import RPH.ProjectiveChart
public import RPH.ModelHeightReduction

@[expose] public section


/-! On the overlap of the two affine charts, interchanging the
homogeneous coordinates realizes inversion. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization
open RPH.ModelHeight
namespace RPH.ProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra
abbrev other : Forms 1 := X 1
theorem other_mem : other ∈ grade 1 1 := isHomogeneous_X ℤ _

variable {R : Type} [CommRing R]

def normalized (g : Forms 1 →+* R) (x : Forms 1) (hx : IsUnit (g x)) :
    Away (grade 1) x →+* R :=
  (IsLocalization.Away.lift (S := Localization.Away x) x hx).comp (algebraMap _ _)

theorem normalized_mk (g : Forms 1 →+* R) {x : Forms 1} (hx : IsUnit (g x))
    {d : ℕ} (hd : x ∈ grade 1 d) (n : ℕ) (P : Forms 1) (hp : P ∈ grade 1 (n • d)) :
    g x ^ n * normalized g x hx (Away.mk (grade 1) hd n P hp) = g P := by
  let L := IsLocalization.Away.lift (S := Localization.Away x) x hx
  have h := congrArg L (IsLocalization.mk'_spec' (Localization.Away x) P
    (⟨x ^ n, n, rfl⟩ : Submonoid.powers x))
  simp only [L,map_mul,IsLocalization.Away.lift_eq,map_pow] at h
  rw [normalized,RingHom.comp_apply,HomogeneousLocalization.algebraMap_apply,
    Away.val_mk,Localization.mk_eq_mk']
  exact h

theorem overlap {x y z : Forms 1} (hx : x ∈ grade 1 1) (hy : y ∈ grade 1 1)
    (hz : z = x * y) (g : Forms 1 →+* R) (hu : IsUnit (g z)) :
    (normalized g z hu).comp (awayMap (grade 1) hy hz) =
      normalized g x (isUnit_of_dvd_unit (map_dvd g ⟨y,hz⟩) hu) := by
  apply RingHom.ext
  intro t
  obtain ⟨n,P,hp,rfl⟩ := Away.mk_surjective (grade 1) hx t
  rw [RingHom.comp_apply,awayMap_mk]
  apply (hu.pow n).mul_left_cancel
  rw [normalized_mk,map_mul,map_pow]
  conv_rhs =>
    lhs
    rw [hz,map_mul,mul_pow,mul_comm]
  rw [mul_assoc,normalized_mk,mul_comm]

def pair (r s : R) : Forms 1 →+* R :=
  eval₂Hom (Int.castRingHom R) (Fin.cases r (fun _ => s))

theorem pair_left (r s : R) : pair r s (pivot 1) = r := by
  rw [pair,pivot,eval₂Hom_X']
  rfl

theorem pair_right (r s : R) : pair r s other = s := by
  rw [pair,other,eval₂Hom_X']
  rfl

def first : ChartRing 1 →+* Polynomial ℤ :=
  (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1)).toRingEquiv.toRingHom.comp (evaluate 1)

def second : Away (grade 1) other →+* Polynomial ℤ :=
  normalized (pair Polynomial.X 1) other (by rw [pair_right]; exact isUnit_one)

def reverseChart : affine (Polynomial ℤ) ⟶ line :=
  pull second ≫ Proj.awayι (grade 1) other other_mem (by decide)

theorem chart_eq :
    chart = pull first ≫ Proj.awayι (grade 1) (pivot 1) (pivot_mem 1) (by decide) := by
  unfold chart standard
  rw [← Category.assoc]
  unfold first pull
  rw [CommRingCat.ofHom_comp,Spec.map_comp]
  rfl

def substitute (r : R) : Polynomial ℤ →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) r

theorem first_eval (r : R) :
    ((substitute r).comp (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1)).toRingEquiv.toRingHom).comp
      (dehom 1) = pair 1 r := by
  apply MvPolynomial.ringHom_ext' (RingHom.ext_int _ _)
  intro i
  induction i using Fin.cases with
  | zero =>
    rw [RingHom.comp_apply,show X 0 = pivot 1 from rfl,dehom_pivot,map_one,pair_left]
  | succ i =>
    rw [RingHom.comp_apply,dehom,eval₂Hom_X',Fin.cases_succ,RingHom.comp_apply,pair,eval₂Hom_X',
      Fin.cases_succ]
    change Polynomial.eval₂ _ r (MvPolynomial.eval₂ _ _ (X i)) = _
    rw [MvPolynomial.eval₂_X,Polynomial.eval₂_X]

theorem normalized_first (r : R) (h : IsUnit (pair 1 r (pivot 1))) :
    normalized (pair 1 r) (pivot 1) h = (substitute r).comp first := by
  apply RingHom.ext
  intro t
  obtain ⟨n,P,hp,rfl⟩ := Away.mk_surjective (grade 1) (pivot_mem 1) t
  have he := normalized_mk _ h (pivot_mem 1) n P hp
  rw [pair_left,one_pow,one_mul] at he
  rw [he,first,RingHom.comp_apply,RingHom.comp_apply,evaluate_mk]
  exact (DFunLike.congr_fun (first_eval r) P).symm

theorem normalized_second (r s : R) (hrs : r * s = 1) (h : IsUnit (pair 1 r other)) :
    normalized (pair 1 r) other h = (substitute s).comp second := by
  have e (i) : pair 1 r (X i) = r * ((substitute s).comp (pair Polynomial.X 1)) (X i) := by
    induction i using Fin.cases with
    | zero =>
      change pair 1 r (pivot 1) = _ * substitute s (pair Polynomial.X 1 (pivot 1))
      rw [pair_left,pair_left]
      change 1 = r * Polynomial.eval₂ _ s Polynomial.X
      rw [Polynomial.eval₂_X,hrs]
    | succ i =>
      simp only [pair,eval₂Hom_X',Fin.cases_succ,RingHom.comp_apply,map_one,mul_one]
  apply RingHom.ext
  intro t
  obtain ⟨n,P,hp,rfl⟩ := Away.mk_surjective (grade 1) other_mem t
  apply (h.pow n).mul_left_cancel
  rw [normalized_mk,pair_right,RingHom.comp_apply]
  have hh := normalized_mk (R := Polynomial ℤ) (pair Polynomial.X 1)
    (show IsUnit _ by rw [pair_right]; exact isUnit_one) other_mem n P hp
  change pair Polynomial.X 1 other ^ n *
    second (Away.mk (grade 1) other_mem n P hp) = pair Polynomial.X 1 P at hh
  rw [pair_right,one_pow,one_mul] at hh
  rw [hh]
  exact scale 1 _ _ _ e (show P ∈ grade 1 n by simpa using hp)

theorem reciprocal (r s : R) (hrs : r * s = 1) :
    atValue r ≫ chart = atValue s ≫ reverseChart := by
  let z := pivot 1 * other
  have h : IsUnit (pair 1 r z) := by
    rw [show z = _ from rfl,map_mul,pair_left,pair_right,one_mul]
    exact isUnit_of_dvd_unit ⟨s,hrs.symm⟩ isUnit_one
  have a := overlap (pivot_mem 1) other_mem (show z = _ from rfl) (pair 1 r) h
  have b := overlap other_mem (pivot_mem 1) (show z = other * pivot 1 from mul_comm _ _) (pair 1 r) h
  rw [normalized_first] at a
  rw [normalized_second r s hrs] at b
  rw [chart_eq,reverseChart]
  change pull (substitute r) ≫ _ = pull (substitute s) ≫ _
  simp only [pull,← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp]
  rw [← a,← b,CommRingCat.ofHom_comp,CommRingCat.ofHom_comp,Spec.map_comp,Spec.map_comp,
    Category.assoc,Category.assoc,Proj.SpecMap_awayMap_awayι,Proj.SpecMap_awayMap_awayι]

theorem exchange :
    reverseChart ⁻¹ᵁ Proj.basicOpen (grade 1) (pivot 1) =
      chart ⁻¹ᵁ Proj.basicOpen (grade 1) other := by
  rw [reverseChart,chart_eq,Scheme.Hom.comp_preimage,Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen (grade 1) other_mem (by decide) (pivot_mem 1) (by decide),
    Proj.awayι_preimage_basicOpen (grade 1) (pivot_mem 1) (by decide) other_mem (by decide)]
  suffices second (Away.isLocalizationElem other_mem (pivot_mem 1)) =
      first (Away.isLocalizationElem (pivot_mem 1) other_mem) by
    exact congrArg PrimeSpectrum.basicOpen this
  unfold Away.isLocalizationElem
  have he (P : Forms 1) (hp : P ∈ grade 1 (1 • (1 : ℕ))) :
      second (Away.mk (grade 1) other_mem 1 P hp) = pair Polynomial.X 1 P := by
    have h := normalized_mk (R := Polynomial ℤ) (pair Polynomial.X 1)
      (show IsUnit _ by rw [pair_right]; exact isUnit_one) other_mem 1 P hp
    change pair Polynomial.X 1 other ^ 1 *
      second (Away.mk (grade 1) other_mem 1 P hp) = pair Polynomial.X 1 P at h
    rwa [pair_right,one_pow,one_mul] at h
  rw [he,first,RingHom.comp_apply,evaluate_mk,pow_one,pow_one,pair_left]
  change Polynomial.X =
    MvPolynomial.eval₂ Polynomial.C (fun _ => Polynomial.X) (dehom 1 (X (Fin.succ (0 : Fin 1))))
  rw [dehom,eval₂Hom_X',Fin.cases_succ,MvPolynomial.eval₂_X]

end RPH.ProjectiveLine
