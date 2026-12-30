module

public import RPH.CoefficientElementary

@[expose] public section


/-! The discriminant of a monic polynomial, in descending coefficient order.
The elementary symmetric coordinates are taken in the negatives of the roots. -/

noncomputable section
open MvPolynomial Finset RPH.Groups
open scoped Classical
namespace RPH.Disc
variable {d : ℕ} {R : Type} [CommRing R]

def vand (x : Fin d → R) : R := (Matrix.vandermonde x).det

theorem vand_prod (x : Fin d → R) : vand x = ∏ i, ∏ j ∈ Ioi i, (x j - x i) :=
  Matrix.det_vandermonde _

theorem vand_sq_symm (d : ℕ) : IsSymmetric (vand (X : Fin d → MvPolynomial (Fin d) ℤ)^2) := by
  intro σ
  have eq : (rename σ (R := ℤ)).toRingHom.mapMatrix (Matrix.vandermonde X) =
      (Matrix.vandermonde X).submatrix σ id := by
    ext i j
    simp [RingHom.mapMatrix_apply,Matrix.vandermonde_apply]
  unfold vand
  rw [map_pow]
  change ((rename σ (R := ℤ)).toRingHom (Matrix.vandermonde X).det)^2 = _
  rw [RingHom.map_det,eq,Matrix.det_permute,mul_pow]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]

/-- The universal monic discriminant, defined integrally. -/
def poly (d : ℕ) : MvPolynomial (Fin d) ℤ :=
  (esymmAlgEquiv (Fin d) ℤ (Fintype.card_fin d)).symm ⟨_,vand_sq_symm d⟩

def disc (v : Fin d → ℤ) : ℤ := eval v (poly d)

theorem poly_vieta (d : ℕ) :
    bind₁ (fun i : Fin d => esymm (Fin d) ℤ (i.val+1)) (poly d) = vand X ^ 2 := by
  have h := (esymmAlgEquiv (Fin d) ℤ (Fintype.card_fin d)).apply_symm_apply
    ⟨_,vand_sq_symm d⟩
  rw [esymmAlgEquiv_apply] at h
  have h' := congrArg Subtype.val h
  rw [esymmAlgHom_apply,aeval_eq_bind₁] at h'
  exact h'

theorem poly_map (f : ℤ →+* R) (d : ℕ) :
    bind₁ (fun i : Fin d => esymm (Fin d) R (i.val+1)) (map f (poly d)) = vand X ^ 2 := by
  have h := congrArg (map f) (poly_vieta d)
  simpa only [map_bind₁,map_esymm,vand_prod,map_pow,map_prod,map_sub,map_X] using h

theorem poly_eval (f : ℤ →+* R) (x : Fin d → R) :
    eval (Coefficient.first d x) (map f (poly d)) = vand x ^ 2 := by
  have h := congrArg (aeval (R := R) x) (poly_map f d)
  rw [aeval_bind₁] at h
  simp only [esymm,aeval_eq_eval,vand_prod,map_pow,map_prod,map_sub,map_sum,eval_X] at h
  rw [vand_prod]
  exact h

theorem poly_roots (f : ℤ →+* R) (x v : Fin d → R)
    (h : monicFamily v = ∏ i, (Polynomial.X - Polynomial.C (x i))) :
    eval v (map f (poly d)) = ∏ i, ∏ j ∈ Ioi i, (x j - x i)^2 := by
  have he := Coefficient.coeff_eq (Fintype.card_fin d) (-x) v (by simpa [sub_eq_add_neg] using h)
  rw [← he,poly_eval,vand_prod,← prod_pow]
  apply prod_congr rfl
  intro i _
  rw [← prod_pow]
  apply prod_congr rfl
  intro j _
  simp only [Pi.neg_apply]
  ring

end RPH.Disc
