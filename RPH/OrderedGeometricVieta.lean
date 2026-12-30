module

public import RPH.OrderedGeometricPresentation

@[expose] public section


/-! Universal polynomials for the unrestricted and fixed constant
term. Coefficient extraction gives uniqueness over arbitrary rings. -/
noncomputable section
open Polynomial
namespace RPH.Ordered.Geometric
open FreeClosure
variable {s m N : ℕ} {B : Type} [CommRing B]

def ordinary (s : ℕ) : (Params s ℂ)[X] := Groups.monicFamily MvPolynomial.X

def fixed (s : ℕ) (c : ℂ) : (Params s ℂ)[X] :=
  Groups.monicFamily (Fin.snoc MvPolynomial.X (MvPolynomial.C c))

theorem ordinary_coeff (s : ℕ) (i : Fin s) :
    ∃ n, (ordinary s).coeff n = MvPolynomial.X i :=
  ⟨_,Joint.coeff_family _ _⟩

theorem fixed_coeff (s : ℕ) (c : ℂ) (i : Fin s) :
    ∃ n, (fixed s c).coeff n = MvPolynomial.X i :=
  ⟨_,(Joint.coeff_family _ i.castSucc).trans (Fin.snoc_castSucc _ _ _)⟩

theorem ordinary_image (φ : Params s ℂ →+* B) :
    (ordinary s).map φ = Groups.monicFamily (φ ∘ MvPolynomial.X) := Groups.monic_map _ _

theorem fixed_image (c : ℂ) (φ : Params s ℂ →+* B) :
    (fixed s c).map φ = Groups.monicFamily (Fin.snoc (φ ∘ MvPolynomial.X) (φ (MvPolynomial.C c))) := by
  rw [fixed,Groups.monic_map]
  congr 1
  funext i
  cases i using Fin.lastCases <;> simp

theorem fixed_zero (s : ℕ) (c : ℂ) : (fixed s c).eval 0 = MvPolynomial.C c := by
  rw [← coeff_zero_eq_eval_zero,← show s+1-((Fin.last s).val+1) = 0 by simp,
    fixed,Joint.coeff_family,Fin.snoc_last]

theorem vieta [Algebra ℂ B] {J : Type} [Fintype J] (v : J → B) (h : Fintype.card J = s) :
    Groups.monicFamily (topE s v) = ∏ i, (X + C (v i)) := by
  subst s
  have h : Groups.monicFamily (fun i : Fin (Fintype.card J) =>
      MvPolynomial.esymm J ℂ (i.val+1)) =
      ∏ i : J, (X + C (MvPolynomial.X i)) := by
    rw [MvPolynomial.prod_C_add_X_eq_sum_esymm,Finset.sum_range_succ',
      ← Fin.sum_univ_eq_sum_range, add_comm]
    simp [Groups.monicFamily,MvPolynomial.esymm_zero]
  have H := congrArg (Polynomial.map (MvPolynomial.aeval (R := ℂ) v).toRingHom) h
  simp only [Groups.monic_map,Polynomial.map_prod, Polynomial.map_add,Polynomial.map_C,
    Polynomial.map_X,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.aeval_X] at H
  exact H

theorem ordinary_factor [Algebra ℂ B] (v : Fin s → B) :
    (ordinary s).map (MvPolynomial.aeval (R := ℂ) (topE s v)).toRingHom =
      ∏ i, (X + C (v i)) := by
  rw [ordinary_image,show (MvPolynomial.aeval (R := ℂ) (topE s v)).toRingHom ∘ MvPolynomial.X =
    topE s v from funext fun _ => MvPolynomial.aeval_X _ _]
  exact vieta v (Fintype.card_fin s)

theorem fixed_factor [Algebra ℂ B] (v : Index s → B) {c : ℂ}
    (h : ∏ i, v i = algebraMap ℂ B c) :
    (fixed s c).map (MvPolynomial.aeval (R := ℂ) (topE s v)).toRingHom =
      ∏ i, (X + C (v i)) := by
  rw [fixed_image,← vieta v (show Fintype.card (Index s) = s+1 by simp [Index])]
  congr 1
  funext i
  cases i using Fin.lastCases with
  | cast j => simp [topE]
  | last =>
    rw [Fin.snoc_last]
    change MvPolynomial.aeval _ (MvPolynomial.C c) = _
    rw [MvPolynomial.aeval_C,← h]
    have hcard : (Fin.last s).val + 1 = Fintype.card (Index s) := by simp [Index]
    rw [topE,hcard,MvPolynomial.esymm,← Finset.card_univ,Finset.powersetCard_self]
    simp
end RPH.Ordered.Geometric
