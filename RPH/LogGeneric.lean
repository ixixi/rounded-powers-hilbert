module

public import RPH.LogWedge
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section


/-! The logarithmic top form is nonzero after a generically separable pullback. -/
noncomputable section
namespace RPH.LogForm
open Module KaehlerDifferential
open scoped nonZeroDivisors
variable {K L ι α : Type} [Field K] [Field L] [Algebra K L]

set_option maxHeartbeats 500000 in
/-- The differentials of a transcendence basis remain a basis after any
algebraic extension in characteristic zero. -/
theorem differential_basis [CharZero K] {x : ι → L} (hx : IsTranscendenceBasis K x) :
    ∃ b : Basis ι L (KaehlerDifferential K L), ∀ i, b i = D K L (x i) := by
  let P := MvPolynomial ι K
  let G := IntermediateField.adjoin K (Set.range x)
  let F := FractionRing P
  let e : F ≃ₐ[K] G := hx.1.aevalEquivField
  let _ : Algebra P G := (e.toRingEquiv.toRingHom.comp (algebraMap P F)).toAlgebra
  let _ : Algebra P L := (MvPolynomial.aeval (R := K) x).toAlgebra
  have h (p : P) : algebraMap P L p = algebraMap G L (algebraMap P G p) :=
    (hx.1.aevalEquivField_algebraMap_apply_coe p).symm
  have : IsScalarTower P G L := .of_algebraMap_eq h
  have : IsScalarTower K P L := .of_algebraMap_eq fun r => (MvPolynomial.aeval (R := K) x).commutes r |>.symm
  have : IsFractionRing P G := IsFractionRing.of_algEquiv
    (show F ≃ₐ[P] G from { e.toRingEquiv with commutes' := fun _ => rfl })
  have := hx.isAlgebraic_field
  have := Algebra.FormallyEtale.of_isSeparable G L
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := G) P⁰
  have := Algebra.FormallyEtale.comp P G L
  let b := (mvPolynomialBasis K ι).baseChange L
  refine ⟨b.map (tensorKaehlerEquivOfFormallyEtale K P L),?_⟩
  intro i
  rw [Basis.map_apply,← LinearEquiv.eq_symm_apply]
  have he : x i = algebraMap P L (MvPolynomial.X i) := (MvPolynomial.aeval_X x i).symm
  rw [he,tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  simp [b,Basis.baseChange_apply,mvPolynomialBasis_apply,P]

def dualDeriv (b : Basis ι L (KaehlerDifferential K L)) (j : ι) : Derivation K L L :=
  (b.coord j).compDer (D K L)

theorem differential_det [Fintype ι] [DecidableEq ι] [CharZero K]
    (b : Basis ι L (KaehlerDifferential K L)) {x : ι → L}
    (hx : IsTranscendenceBasis K x) : (Matrix.of (row (dualDeriv b) ∘ x)).det ≠ 0 := by
  obtain ⟨e,he⟩ := differential_basis hx
  have h := (b.isUnit_det e).ne_zero
  rw [Basis.det_apply,← Matrix.det_transpose] at h
  have hm : Matrix.of (row (dualDeriv b) ∘ x) = (b.toMatrix e).transpose := by
    ext i j
    rw [Matrix.transpose_apply,Basis.toMatrix_apply,he]
    rfl
  rwa [hm]

variable {s l : ℕ} [Fintype α] [DecidableEq α]

theorem generic_nonzero [CharZero K]
    (b : Basis (Slots α s l) L (KaehlerDifferential K L)) (u : α → L) (t : Fin s → L)
    (Z : Fin l → L) (hx : IsTranscendenceBasis K (Sum.elim u (Sum.elim t Z)))
    (ht : ∀ i, t i ≠ 0) {c : L} (hc : c ≠ 0) :
    c * (topMatrix (dualDeriv b) (row (dualDeriv b) ∘ u) t Z).det ≠ 0 := by
  let v : Slots α s l → L := Sum.elim (fun _ => 1)
    (Sum.elim (fun i => (t i)⁻¹) (fun _ => 1))
  let A := Matrix.of (row (dualDeriv b) ∘ Sum.elim u (Sum.elim t Z))
  have hm : topMatrix (dualDeriv b) (row (dualDeriv b) ∘ u) t Z =
      Matrix.of (fun i j => v i * A i j) := by
    ext i j
    rcases i with i|i|i <;> simp [v,A,topMatrix,logRow]
  rw [hm,Matrix.det_mul_column]
  refine mul_ne_zero hc (mul_ne_zero (Finset.prod_ne_zero_iff.mpr ?_) (differential_det b hx))
  rintro (i|i|i) _ <;> simp [v,ht]

end RPH.LogForm
