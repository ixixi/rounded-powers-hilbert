module

public import RPH.CoefficientBounds
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval

@[expose] public section


/-! An integral universal subset product, with invariance under every reordering of
the roots. Its descent uses the fundamental theorem of symmetric polynomials. -/
noncomputable section
open Polynomial Equiv
open scoped Classical
namespace RPH.Symmetric
open Bounds
variable {d : ℕ} {K R S α : Type} [Field K] [CommRing R] [CommRing S] [Fintype α]

def order (x : Fin d → R) (t : ℕ) (σ : Perm (Fin d)) : R :=
  ∑ i : Fin d, x (σ i) * (t : R) ^ i.val

def expr (x : Fin d → R) (t s j : ℕ) : R[X] :=
  ∏ A ∈ Finset.univ.filter (fun A : Finset (Perm (Fin d)) => A.card = j),
    (X - C (∏ σ ∈ A, ((s : R) - order x t σ)))

theorem expr_map (x : Fin d → R) (t s j : ℕ) (f : R →+* S) :
    (expr x t s j).map f = expr (f ∘ x) t s j := by
  unfold expr
  rw [Polynomial.map_prod]
  refine Finset.prod_congr rfl fun A _ => ?_
  rw [Polynomial.map_sub,map_X,map_C]
  congr 2
  simp only [order,_root_.map_prod,_root_.map_sub,map_natCast,_root_.map_sum,_root_.map_mul,
    map_pow,Function.comp_apply]

theorem expr_perm (x : Fin d → R) (t s j : ℕ) (g : Perm (Fin d)) :
    expr (x ∘ g) t s j = expr x t s j := by
  unfold expr
  apply Finset.prod_equiv (Equiv.mulLeft g).finsetCongr
  · intro i
    simp [Equiv.finsetCongr_apply]
  intro A _
  rw [Equiv.finsetCongr_apply,Finset.prod_map]
  rfl

def numbering (h : Fintype.card α = d) : α ≃ Fin d :=
  (Fintype.equivFin α).trans (finCongr h)

theorem expr_labels (x : α → K) (t s j : ℕ) (h : Fintype.card α = d) :
    expr (x ∘ (numbering h).symm) t s j = Labels.resolvent x t s j := by
  let e := numbering h
  have ho (σ : Perm α) : Labels.ordering x t σ = order (x ∘ e.symm) t (e.permCongr σ) := by
    simp only [Labels.ordering,Labels.orderPoly,eval_finsetSum,eval_monomial,order]
    rw [← e.sum_comp (fun i => (x ∘ e.symm) ((e.permCongr σ) i) * (t : K)^i.val)]
    simp only [Function.comp_apply,Equiv.permCongr_apply,Equiv.symm_apply_apply]
    rfl
  symm
  unfold expr Labels.resolvent
  apply Finset.prod_equiv e.permCongr.finsetCongr
  · intro i
    simp [Equiv.finsetCongr_apply]
  intro A _
  simp only [Equiv.finsetCongr_apply,Finset.prod_map,Equiv.toEmbedding_apply,Labels.label,
    Labels.subsetPoly,eval_prod,eval_sub,eval_X,eval_C,ho]
  rfl

def formal (d t s j : ℕ) : (ZPoly (Fin d))[X] :=
  expr MvPolynomial.X t s j

theorem symmetric (d t s j n : ℕ) :
    ((formal d t s j).coeff n).IsSymmetric := by
  intro g
  change (MvPolynomial.rename g).toRingHom ((formal d t s j).coeff n) = _
  rw [← coeff_map,formal,expr_map]
  have h : (MvPolynomial.rename g (R := ℤ)).toRingHom ∘ MvPolynomial.X =
      MvPolynomial.X ∘ g := by
    funext
    simp
  rw [h,expr_perm]

def subst (x : Fin d → R) : ZPoly (Fin d) →+* R := (MvPolynomial.aeval x).toRingHom

def elementary (d : ℕ) (i : Fin d) := MvPolynomial.esymm (Fin d) ℤ (i.val+1)

theorem lift_exists (d t s j : ℕ) :
    ∃ p : (ZPoly (Fin d))[X], p.map (subst (elementary d)) = formal d t s j := by
  rw [← mem_lifts,lifts_iff_coeff_lifts]
  intro n
  let q : MvPolynomial.symmetricSubalgebra (Fin d) ℤ :=
    ⟨_,symmetric d t s j n⟩
  obtain ⟨p,hp⟩ := (MvPolynomial.esymmAlgHom_fin_bijective ℤ d).2 q
  refine ⟨p,?_⟩
  have hp' := congrArg Subtype.val hp
  rw [MvPolynomial.esymmAlgHom_apply] at hp'
  exact hp'

def lifted (d t s j : ℕ) := (lift_exists d t s j).choose

theorem subst_comp (x : Fin d → R) (φ : R →+* S) :
    φ.comp (subst x) = subst (φ ∘ x) := by
  apply MvPolynomial.ringHom_ext'
  · exact Subsingleton.elim _ _
  intro i
  simp [subst]

theorem lift_eval (x : Fin d → R) (t s j : ℕ) :
    (lifted d t s j).map
      (subst (fun i : Fin d => (Finset.univ.val.map x).esymm (i.val+1))) =
      expr x t s j := by
  have h : (subst x) ∘ elementary d =
      fun i : Fin d => (Finset.univ.val.map x).esymm (i.val+1) := by
    funext i
    exact MvPolynomial.aeval_esymm_eq_multiset_esymm _ _ _ _
  have he : subst x ∘ MvPolynomial.X = x := by
    funext
    simp [subst]
  rw [← h,← subst_comp,← Polynomial.map_map,lifted,(lift_exists d t s j).choose_spec,
    formal,expr_map,he]

end RPH.Symmetric
