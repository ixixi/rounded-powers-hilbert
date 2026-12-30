module

public import RPH.GroupClosed
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

@[expose] public section


/-! At every regular point of the parameter line one evaluation
specializes all integral roots, preserving their distinctness. -/
noncomputable section
open Polynomial RPH.Ordering
open scoped Classical
namespace RPH.GroupComparison

abbrev T := RatFunc ℂ
abbrev A := Points ℂ[X] T
abbrev genericLine (p : ℂ[X][X]) := p.map (algebraMap ℂ[X] T)

theorem evaluate (t : ℂ) : ∃ φ : A →+* ℂ,
    φ.comp (algebraMap ℂ[X] A) = evalRingHom t := by
  have : FaithfulSMul ℂ[X] A := by
    apply (faithfulSMul_iff_algebraMap_injective _ _).mpr
    intro x y he
    have hj := (algebraMap T (AlgebraicClosure T)).injective.comp (IsFractionRing.injective ℂ[X] T)
    exact hj (congrArg (fun z : A => z.val) he)
  obtain ⟨φ,hφ⟩ := extend_eval (B := A) (evalRingHom t) C (fun x => eval_C)
  let j : AlgebraicClosure ℂ →ₐ[ℂ] ℂ := IsAlgClosed.lift
  exact ⟨j.toRingHom.comp φ,by
    rw [RingHom.comp_assoc,hφ]
    exact RingHom.ext fun x => j.commutes _⟩

variable {p : ℂ[X][X]}

theorem reduced_resultant {K : Type} [Field K] [CharZero K] (f : ℂ[X] →+* K) (h : p.Monic) :
    f (resultant p p.derivative p.natDegree (p.natDegree - 1)) ≠ 0 ↔ (p.map f).Separable := by
  rw [← resultant_map_map,← h.natDegree_map f,← derivative_map,← natDegree_derivative,
    ne_eq,resultant_eq_zero_iff,separable_def]
  simp [(h.map f).ne_zero]

theorem line_separable (h : p.Monic) {t : ℂ} (hs : (p.map (evalRingHom t)).Separable) :
    (genericLine p).Separable := by
  apply (reduced_resultant _ h).mp
  apply (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] T)).mpr
  exact fun hz => (reduced_resultant _ h).mpr hs (by rw [hz,map_zero])

def integralRoot (h : p.Monic) (x : RootSpace (genericLine p)) : A :=
  ⟨x.val,show IsIntegral ℂ[X] _ from ⟨p,h,by
    rw [← aeval_def,← aeval_map_algebraMap T]
    exact aeval_eq_zero_of_mem_rootSet x.property⟩⟩

theorem specialized_equiv {t : ℂ} {φ : A →+* ℂ}
    (hφ : φ.comp (algebraMap ℂ[X] A) = evalRingHom t)
    (h : p.Monic) (hs : (p.map (evalRingHom t)).Separable) :
    ∃ e : RootSpace (genericLine p) ≃ (p.map (evalRingHom t)).rootSet ℂ,
      ∀ x, (e x).val = φ (integralRoot h x) := by
  have hi : Function.Injective (integralRoot h) :=
    fun _ _ e => Subtype.ext (congrArg (fun v : A => v.val) e)
  have he (x) : (p.map (algebraMap ℂ[X] A)).eval (integralRoot h x) = 0 := by
    apply Ordering.eval_zero
    rw [← aeval_map_algebraMap T]
    exact aeval_eq_zero_of_mem_rootSet x.property
  have hc : Fintype.card (RootSpace (genericLine p)) = p.natDegree :=
    (card_rootSet_eq_natDegree (line_separable h hs) (IsAlgClosed.splits _)).trans
      (h.natDegree_map _)
  have hx (j : (p.map (evalRingHom t)).rootSet ℂ) : ∃ x, φ (integralRoot h x) = j.val := by
    refine lift_root φ (h.map _) hi he (hc.trans (h.natDegree_map (algebraMap ℂ[X] A)).symm) ?_
    rw [map_map,hφ]
    exact (mem_rootSet_of_ne hs.ne_zero).mp j.property
  choose g hg using hx
  have hb : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨fun i j he => Subtype.ext (by rw [← hg i,← hg j,he]),
      (card_rootSet_eq_natDegree hs (IsAlgClosed.splits _)).trans
        ((h.natDegree_map _).trans hc.symm)⟩
  let e := Equiv.ofBijective g hb
  refine ⟨e.symm,fun x => ?_⟩
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [Equiv.symm_apply_apply]
  exact (hg y).symm

end RPH.GroupComparison
