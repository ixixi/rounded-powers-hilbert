module

public import RPH.GenericGerms

@[expose] public section


/-! A family over a field of germs can be read as a germ of polynomial
families. The indeterminate is retained throughout this construction. -/
noncomputable section
open Polynomial Filter RPH.Parameters
open scoped Classical
namespace RPH.Series
variable {R S : Type} [CommRing R] [CommRing S]

def point (φ : R →+* S) : Sequences R →+* Sequences S where
  toFun := Germ.map φ
  map_one' := by
    change Germ.map φ (↑(1 : ℕ → R) : Sequences R) = (↑(1 : ℕ → S) : Sequences S)
    rw [Germ.map_coe,Germ.coe_eq]
    exact Eventually.of_forall fun _ => map_one φ
  map_zero' := by
    change Germ.map φ (↑(0 : ℕ → R) : Sequences R) = (↑(0 : ℕ → S) : Sequences S)
    rw [Germ.map_coe,Germ.coe_eq]
    exact Eventually.of_forall fun _ => map_zero φ
  map_add' x y := Germ.inductionOn₂ x y fun a b => Germ.coe_eq.mpr
    (Eventually.of_forall fun n => map_add φ (a n) (b n))
  map_mul' x y := Germ.inductionOn₂ x y fun a b => Germ.coe_eq.mpr
    (Eventually.of_forall fun n => map_mul φ (a n) (b n))

def fixed (R : Type) [CommRing R] : R →+* Sequences R where
  toFun x := (↑(fun _ : ℕ => x) : Sequences R)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def poly (φ : R →+* Sequences S) : R[X] →+* Sequences (S[X]) :=
  eval₂RingHom ((point C).comp φ) (fixed (S[X]) X)

theorem poly_C (φ : R →+* Sequences S) (x : R) :
    poly φ (C x) = point C (φ x) := by simp [poly]

theorem poly_X (φ : R →+* Sequences S) : poly φ X = fixed (S[X]) X := by simp [poly]

theorem poly_coeff (φ : R →+* Sequences S) (p : R[X]) (i : ℕ) :
    Germ.map (fun f : S[X] => f.coeff i) (poly φ p) = φ (p.coeff i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [_root_.map_add,coeff_add,_root_.map_add,← hp,← hq]
    exact Germ.inductionOn₂ (poly φ p) (poly φ q) fun a b => Germ.coe_eq.mpr
      (Eventually.of_forall fun n => coeff_add (a n) (b n) _)
  | monomial j a =>
    rw [← C_mul_X_pow_eq_monomial,_root_.map_mul,poly_C,_root_.map_pow,poly_X,
      ← _root_.map_pow,C_mul_X_pow_eq_monomial,coeff_monomial,apply_ite φ,map_zero]
    generalize φ a = x
    induction x using Germ.inductionOn with
    | h b =>
      split
      · rename_i e
        exact Germ.coe_eq.mpr (Eventually.of_forall fun n => by
          change (C (b n) * X ^ j).coeff i = b n
          simp [e])
      · rename_i e
        exact Germ.coe_eq.mpr (Eventually.of_forall fun n => by
          change (C (b n) * X ^ j).coeff i = 0
          simp [Ne.symm e])

variable {K E : Type} [Field K] [Field E]

theorem coeff_eventual (φ : E →+* Sequences K) {p : E[X]} {q : ℕ → K[X]}
    (h : poly φ p = ↑q) {i : ℕ} (hi : p.coeff i ≠ 0) :
    ∀ᶠ n in atTop, (q n).coeff i ≠ 0 := by
  have hu := (isUnit_iff_ne_zero.mpr hi).map φ
  rw [← poly_coeff, h, Germ.map_coe] at hu
  exact GenericGerms.unit_nonzero hu

theorem nonunit_eventual (φ : E →+* Sequences K) {p : E[X]} {q : ℕ → K[X]}
    (h : poly φ p = ↑q) (hu : ¬ IsUnit p) :
    ∀ᶠ n in atTop, ¬ IsUnit (q n) := by
  by_cases hz : p = 0
  · rw [hz,map_zero] at h
    have he : (0 : ℕ → K[X]) =ᶠ[atTop] q := Germ.coe_eq.mp h
    exact he.mono fun n hn => by rw [← hn,Pi.zero_apply]; exact not_isUnit_zero
  have hd : p.natDegree ≠ 0 := by
    intro h0
    exact hu (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hz,h0];rfl))
  filter_upwards [coeff_eventual φ h (leadingCoeff_ne_zero.mpr hz)] with n hn
  intro e
  exact hn (coeff_eq_zero_of_natDegree_lt (by rw [natDegree_eq_zero_of_isUnit e];omega))

theorem irreducible (φ : E →+* Sequences K) {p : E[X]} {q : ℕ → K[X]}
    (h : poly φ p = ↑q) (hq : ∀ᶠ n in atTop, Irreducible (q n)) : Irreducible p := by
  constructor
  · intro hu
    obtain ⟨r,hr⟩ := isUnit_iff_exists_inv.mp hu
    have he := congrArg (poly φ) hr
    rw [_root_.map_mul,map_one,h] at he
    obtain ⟨x,hx⟩ : ∃ x : ℕ → K[X], poly φ r = ↑x := Germ.inductionOn (poly φ r)
      fun x => ⟨x,rfl⟩
    rw [hx] at he
    have ev : q*x =ᶠ[atTop] 1 := Germ.coe_eq.mp he
    obtain ⟨n,hn,hm⟩ := (hq.and ev).exists
    exact hn.not_isUnit (isUnit_iff_exists_inv.mpr ⟨x n, hm⟩)
  intro a b he
  by_contra! hu
  obtain ⟨x,hx⟩ : ∃ x : ℕ → K[X], poly φ a = ↑x := Germ.inductionOn (poly φ a)
    fun x => ⟨x,rfl⟩
  obtain ⟨y,hy⟩ : ∃ y : ℕ → K[X], poly φ b = ↑y := Germ.inductionOn (poly φ b)
    fun y => ⟨y,rfl⟩
  rw [he,_root_.map_mul,hx,hy] at h
  have ev : x*y =ᶠ[atTop] q := Germ.coe_eq.mp h
  obtain ⟨n,hn,hm,hx',hy'⟩ := (hq.and (ev.and ((nonunit_eventual φ hx hu.1).and
    (nonunit_eventual φ hy hu.2)))).exists
  exact (hn.isUnit_or_isUnit (show q n = x n * y n from hm.symm)).elim hx' hy'

end RPH.Series
