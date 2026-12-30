module

public import RPH.SeriesSpec
public import RPH.CoefficientBounds

@[expose] public section


/-! Every scalar coefficient with a fixed degree bound may be included
among finitely many parameters. A single polynomial over the function
field then represents the whole family. -/
noncomputable section
open Filter Polynomial RPH.Parameters RPH.Bounds
open scoped Classical
namespace RPH.Series
variable {k D : ℕ} {K E I : Type} [Field K] [Field E]

theorem ev_germ (φ : E →+* Sequences K) {x : I → E} {y : ℕ → I → K}
    (h : ∀ i, φ (x i) = ↑(fun n => y n i)) (p : ZPoly I) :
    φ (ev x p) = ↑(fun n => ev (y n) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [Bounds.ev,MvPolynomial.eval₂Hom_C,Int.coe_castRingHom,_root_.map_intCast]
    exact (map_intCast (fixed K) a).symm
  | add p q hp hq =>
    simp only [_root_.map_add,hp,hq]
    rfl
  | mul_X p i hp =>
    rw [_root_.map_mul,_root_.map_mul,hp,
      show ev x (MvPolynomial.X i) = x i from MvPolynomial.eval₂Hom_X' ..,h]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun n => by
      simp [Bounds.ev])

theorem pol_germ (φ : E →+* Sequences K) {x : I → E} {y : ℕ → I → K}
    (h : ∀ i, φ (x i) = ↑(fun n => y n i)) (p : MvPolynomial (Fin k) (ZPoly I)) :
    mv k φ (MvPolynomial.map (ev x) p) =
      ↑(fun n => MvPolynomial.map (ev (y n)) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.map_C,mv_C,ev_germ φ h]
    rfl
  | add p q hp hq =>
    simp only [_root_.map_add,hp,hq]
    rfl
  | mul_X p i hp =>
    simp only [_root_.map_mul,MvPolynomial.map_X,mv_X,hp]
    rfl

theorem template (φ : E →+* Sequences K) {x : I → E} {y : ℕ → I → K}
    (h : ∀ i, φ (x i) = ↑(fun n => y n i)) (p : Template k I) :
    represents φ (applyAt p x) (fun n => applyAt p (y n)) := by
  unfold represents applyAt
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add,_root_.map_add,hp,hq]
    rfl
  | monomial j a =>
    simp only [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_pow,
      map_X,map_C,_root_.map_mul,_root_.map_pow,poly_C,poly_X,pol_germ φ h]
    rfl

def terms (k D : ℕ) : Finset (Index k) :=
  (Finset.range (D+1)).product (box k D)

theorem position {Q : Family k K} (hQ : totalDegree Q ≤ D) {i : Index k}
    (hi : coordinates Q i ≠ 0) : i ∈ terms k D := by
  have hn : i.1 ∈ Q.support := mem_support_iff.mpr fun e => hi
    (by simp [coordinates,e])
  have ht := (Finset.le_sup (f := fun j => j + (Q.coeff j).totalDegree) hn).trans hQ
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
    mem_box (show (Q.coeff i.1).totalDegree ≤ D by omega) (MvPolynomial.mem_support_iff.mpr hi)⟩

theorem family (φ : E →+* Sequences K) (Q : ℕ → Family k K)
    (hQ : ∀ n, totalDegree (Q n) ≤ D) (x : ↥(terms k D) → E)
    (h : ∀ i, φ (x i) = ↑(fun n => coordinates (Q n) i.val)) :
    ∃ F : Family k E, represents φ F Q := by
  let w (i : Index k) := if e : i ∈ terms k D then x ⟨i,e⟩ else 0
  have he (i) : φ (w i) = ↑(fun n => coordinates (Q n) i) := by
    unfold w
    split
    · exact h _
    · rename_i hi
      rw [map_zero]
      exact Germ.coe_eq.mpr (Eventually.of_forall fun n => (by
        exact (not_ne_iff.mp (mt (position (hQ n)) hi)).symm))
  have ht := template φ (x := w) (y := fun n => coordinates (Q n)) he (input k D)
  simp only [apply_input _ (hQ _)] at ht
  exact ⟨_,ht⟩

end RPH.Series
