module

public import RPH.SeriesField
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section


/-! Distinguishing substitution of the integer point from the fresh
indeterminates that must survive specialization of the coefficients. -/
noncomputable section
open Filter RPH.Parameters Polynomial
open scoped Classical
namespace RPH.Series
variable {R S : Type} [CommRing R] [CommRing S]

def fiber (g : ℕ → R →+* S) : Sequences R →+* Sequences S where
  toFun := Germ.map' (fun x n => g n (x n)) fun _ _ h => h.mono fun _ e => congrArg _ e
  map_one' := Germ.coe_eq.mpr (Eventually.of_forall fun n => map_one (g n))
  map_zero' := Germ.coe_eq.mpr (Eventually.of_forall fun n => map_zero (g n))
  map_add' x y := Germ.inductionOn₂ x y fun a b => Germ.coe_eq.mpr
    (Eventually.of_forall fun n => map_add (g n) (a n) (b n))
  map_mul' x y := Germ.inductionOn₂ x y fun a b => Germ.coe_eq.mpr
    (Eventually.of_forall fun n => map_mul (g n) (a n) (b n))

theorem point_poly (σ : R →+* Sequences S) {W : Type} [CommRing W] (f : ℕ → S →+* W)
    (p : R[X]) :
    fiber (fun n => mapRingHom (f n)) (poly σ p) = poly ((fiber f).comp σ) p := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => rw [_root_.map_add,_root_.map_add,_root_.map_add,hp,hq]
  | monomial j a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [_root_.map_mul,_root_.map_pow,poly_X,poly_C,RingHom.comp_apply]
    apply congrArg₂ (· * ·)
    · generalize σ a = x
      exact Germ.inductionOn x fun b => Germ.coe_eq.mpr
        (Eventually.of_forall fun n => map_C (f n) (a := b n))
    · apply congrArg (· ^ j)
      exact Germ.coe_eq.mpr (Eventually.of_forall fun n => map_X (f n))

theorem evaluate (σ : R →+* Sequences S) (y : ℕ → S) (p : R[X]) :
    p.eval₂ σ (↑y) = fiber (fun n => evalRingHom (y n)) (poly σ p) := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => rw [eval₂_add,hp,hq,_root_.map_add,_root_.map_add]
  | monomial j a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,_root_.map_mul,_root_.map_pow,poly_X,poly_C]
    apply congrArg₂ (· * ·)
    · generalize σ a = x
      exact Germ.inductionOn x fun b => Germ.coe_eq.mpr
        (Eventually.of_forall fun n => (show b n = (C (b n)).eval (y n) from eval_C.symm))
    · apply congrArg (· ^ j)
      exact Germ.coe_eq.mpr (Eventually.of_forall fun n => (show y n = X.eval (y n) from eval_X.symm))

theorem poly_comp (φ : R →+* S) {W : Type} [CommRing W] (σ : S →+* Sequences W)
    (p : R[X]) : poly σ (p.map φ) = poly (σ.comp φ) p := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => rw [Polynomial.map_add,_root_.map_add,_root_.map_add,hp,hq]
  | monomial j a =>
    rw [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_pow,map_C,map_X]
    simp only [_root_.map_mul,_root_.map_pow,poly_C,poly_X,RingHom.comp_apply]

variable {K E L : Type} [Field K] [Field E] [Field L] {k : ℕ}
variable (φ : E →+* Sequences K) {F : Family k E} {Q : ℕ → Family k K}

def represents (F : Family k E) (Q : ℕ → Family k K) : Prop :=
  poly (mv k φ) F = (↑Q : Sequences (Family k K))

theorem represents.generic (h : represents φ F Q) :
    poly (fresh k φ) (RPH.generic F) =
      (↑(fun n : ℕ => RPH.generic (Q n)) : Sequences ((Functions k K)[X])) := by
  rw [RPH.generic,poly_comp]
  have he : (fresh k φ).comp (algebraMap (Params k E) (Functions k E)) =
      (fiber fun _ => algebraMap (Params k K) (Functions k K)).comp (mv k φ) := by
    apply RingHom.ext
    intro x
    rw [RingHom.comp_apply,RingHom.comp_apply]
    rw [show fresh k φ (algebraMap _ _ x) = _ from fresh_pol φ x,mv_field,RingHom.comp_apply]
    exact Germ.inductionOn (mv k φ x) fun _ => rfl
  rw [he,← point_poly,show poly (mv k φ) F = ↑Q from h]
  rfl

theorem generic_irreducible (h : represents φ F Q)
    (hi : ∀ᶠ n in atTop, Irreducible (generic (Q n))) : Irreducible (generic F) :=
  irreducible _ (h.generic φ) hi

def zEval (φ : E →+* Sequences K) (z : ℕ → Fin k → ℤ) :
    Params k E →+* Sequences K :=
  (fiber fun n => MvPolynomial.eval (fun i => (z n i : K))).comp (mv k φ)

abbrev dominates (φ : E →+* Sequences K) (z : ℕ → Fin k → ℤ) : Prop :=
  ∀ p : ↥(nonZeroDivisors (Params k E)), IsUnit (zEval φ z p.val)

theorem specialized (h : represents φ F Q) {z : ℕ → Fin k → ℤ} (hz : dominates φ z)
    (y : ℕ → K) (hy : ∀ᶠ n in atTop, (specialize (Q n) (z n)).IsRoot (y n)) :
    (generic F).eval₂ (IsLocalization.lift hz) (↑y : Sequences K) = 0 := by
  rw [evaluate,generic,poly_comp]
  have he : (IsLocalization.lift hz : Functions k E →+* Sequences K).comp
      (algebraMap (Params k E) (Functions k E)) = zEval φ z :=
    by apply RingHom.ext; intro b; rw [RingHom.comp_apply,IsLocalization.lift_eq hz]
  rw [he,zEval,← point_poly,show poly (mv k φ) F = ↑Q from h]
  exact Germ.coe_eq.mpr hy

theorem root_model (h : represents φ F Q) {z : ℕ → Fin k → ℤ} (hz : dominates φ z)
    (y : ℕ → K) (hy : ∀ᶠ n in atTop, (specialize (Q n) (z n)).IsRoot (y n)) :
    ∃ ρ : AdjoinRoot (generic F) →+* Sequences K,
      ρ.comp ((AdjoinRoot.of _).comp (algebraMap E (Functions k E))) = φ ∧
      ρ (AdjoinRoot.root _) = ↑y := by
  have he := specialized φ h hz y hy
  refine ⟨AdjoinRoot.lift _ _ he,?_,AdjoinRoot.lift_root he⟩
  rw [← RingHom.comp_assoc,AdjoinRoot.lift_comp_of]
  apply RingHom.ext
  intro a
  change (IsLocalization.lift hz : Functions k E →+* Sequences K)
    (Constants.pol (MvPolynomial.C a)) = φ a
  rw [Constants.pol,IsLocalization.lift_eq hz,zEval,RingHom.comp_apply,mv_C]
  generalize φ a = x
  exact Germ.inductionOn x fun b => Germ.coe_eq.mpr
    (Eventually.of_forall fun n => MvPolynomial.eval_C (b n))

end RPH.Series
