module

public import RPH.WeightedTranslation
public import Mathlib.Algebra.Squarefree.Basic

@[expose] public section


/-! A polynomial in just the affine variables stays squarefree after
adjoining independent Laurent variables. The coordinate bounds on the
support of a product force every divisor to have a single torus exponent. -/

noncomputable section
open RPH.Laurent RPH.GenericLaurent RPH.WeightedTranslation RPH.GenericTranslation
open AddMonoidAlgebra
open scoped Classical
namespace RPH.Disc
variable {s k : ℕ} {K : Type} [Field K]

def atOne (K : Type) [Field K] (s k : ℕ) :
    RingOf K s k →+* MvPolynomial (Fin k) K :=
  evalRing MvPolynomial.C (fun _ => 1) MvPolynomial.X rfl (fun _ _ => (one_mul _).symm)

theorem atOne_affine (s : ℕ) (G : MvPolynomial (Fin k) K) :
    atOne K s k (MvPolynomial.aeval (affineMon K s) G) = G := by
  have h (a : K) : atOne K s k (algebraMap K _ a) = MvPolynomial.C a :=
    eval_constant _ _ _ _ _ _
  have hx (i : Fin k) : atOne K s k (affineMon K s i) = MvPolynomial.X i :=
    eval_affine _ _ _ _ _ _
  induction G using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C,h]
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,map_mul,hp,MvPolynomial.aeval_X,hx]

theorem affine_bound (G : MvPolynomial (Fin k) K) (w : Exponent s k →+ ℤ)
    (hw : ∀ I, w (exponent 0 I) = 0) :
    ∀ x ∈ (MvPolynomial.aeval (affineMon K s) G).coeff.support, w x ≤ 0 := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C]
    exact bound_single _ 0 a _ (map_zero _).le
  | add p q hp hq => rw [map_add]; exact bound_add _ _ _ _ hp hq
  | mul_X p i hp =>
    rw [map_mul,MvPolynomial.aeval_X]
    exact bound_mul w _ _ 0 0 hp (bound_single _ _ _ _ (hw (Pi.single i 1)).le)

theorem single_torus (G : MvPolynomial (Fin k) K) (P : RingOf K s k)
    (hG : G ≠ 0) (hP : P ∣ MvPolynomial.aeval (affineMon K s) G) :
    ∃ u : Fin s → ℤ, ∀ x ∈ P.coeff.support, ofLex (ofLex x).1 = u := by
  obtain ⟨Q,hQ⟩ := hP
  have hn : P*Q ≠ 0 := by
    intro hh
    apply hG
    rw [← atOne_affine s G,hQ,hh,map_zero]
  obtain ⟨y,hy⟩ := Finsupp.support_nonempty_iff.mpr
    (show Q.coeff ≠ 0 from fun e => right_ne_zero_of_mul hn (AddMonoidAlgebra.ext e))
  refine ⟨-ofLex (ofLex y).1,fun x hx => ?_⟩
  funext i
  let w : Exponent s k →+ ℤ := {
    toFun := fun u => ofLex (ofLex u).1 i
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  have h (v : Exponent s k →+ ℤ) (hv : ∀ I, v (exponent 0 I) = 0) : v x + v y ≤ 0 := by
    have ha := affine_bound G v hv
    rw [hQ] at ha
    exact (product_support_iff v P Q 0).mp ha _ hx _ hy
  have hu := h w (fun _ => rfl)
  have hl := h (-w) (fun _ => rfl)
  change w x = -w y
  rw [AddMonoidHom.neg_apply,AddMonoidHom.neg_apply] at hl
  omega

theorem affine_factor (P : RingOf K s k) (u : Fin s → ℤ)
    (hu : ∀ x ∈ P.coeff.support, ofLex (ofLex x).1 = u) :
    P = torusMon K k u * MvPolynomial.aeval (affineMon K s) (atOne K s k P) := by
  have h : P = ∑ x ∈ P.coeff.support, single x (P.coeff x) := (sum_coeff_single _).symm
  rw [h,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  let I := ofLex (ofLex x).2
  let a := P.coeff x
  rw [← hu x hx]
  let t := ofLex (ofLex x).1
  change single (exponent t I) a = torusMon K k t *
    MvPolynomial.aeval (affineMon K s) (atOne K s k (single (exponent t I) a))
  rw [WeightedTranslation.single_eq]
  have h₀ : atOne K s k (algebraMap K _ a) = MvPolynomial.C a :=
    eval_constant _ _ _ _ _ _
  have ht (t : Fin s → ℤ) : atOne K s k (torusMon K k t) = 1 :=
    eval_torus _ _ _ _ _ _
  have hz (i : Fin k) : atOne K s k (affineMon K s i) = MvPolynomial.X i :=
    eval_affine _ _ _ _ _ _
  simp only [mon,powProduct,map_mul,h₀,ht,map_prod,map_pow,hz,MvPolynomial.aeval_C,
    MvPolynomial.aeval_X,one_mul]
  ring

theorem affine_squarefree (s : ℕ) (G : MvPolynomial (Fin k) K) (hG : Squarefree G) :
    Squarefree (MvPolynomial.aeval (affineMon K s) G : RingOf K s k) := by
  intro P hP
  have h := map_dvd (atOne K s k) hP
  rw [map_mul,atOne_affine] at h
  obtain ⟨u,hu⟩ := single_torus G P hG.ne_zero ((dvd_mul_right _ _).trans hP)
  rw [affine_factor P u hu]
  refine IsUnit.mul ?_ ((hG _ h).map _)
  exact isUnit_iff_exists_inv.mpr ⟨torusMon K k (-u),by rw [← torus_mul,add_neg_cancel,torus_zero]⟩

end RPH.Disc
