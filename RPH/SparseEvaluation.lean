module

public import RPH.SparseColumns
public import RPH.SparseTorusEquiv

@[expose] public section


/-! Evaluation of vector monomials and logarithmic derivatives on a torus. -/
noncomputable section
open scoped Classical
open RPH.Laurent AddMonoidAlgebra Finset Multiplicative
namespace RPH.Sparse
variable {s d J : ℕ} {I K : Type} [Field K] [Algebra ℂ K]

theorem phase_eq (u : Fin s → ℤ) :
    vecMon u 1 1 = monomialHom s (ofAdd u) := by
  rw [vecMon, one_smul]
  rfl

theorem phase_ne (φ : R s →ₐ[ℂ] K) (u : Fin s → ℤ) : φ (vecMon u 1 1) ≠ 0 := by
  rw [phase_eq]
  exact ((((monomialHom s).toHomUnits (ofAdd u)).isUnit).map φ).ne_zero

theorem evaluate_vec (φ : R s →ₐ[ℂ] K) (u : Fin s → ℤ) (m : ℤ) (c : ℂ) :
    φ (vecMon u m c) = algebraMap ℂ K c * φ (vecMon u 1 1) ^ m := by
  have hm : vecMon u m c = algebraMap ℂ (R s) c * monomialHom s (ofAdd (m • u)) := by
    change single _ c = single 0 c * single _ 1
    rw [single_mul_single,zero_add,mul_one]
    rfl
  rw [hm,map_mul,AlgHom.commutes,phase_eq,ofAdd_zsmul]
  congr 1
  let t := (φ.toMonoidHom.comp (monomialHom s)).toHomUnits
  change (↑(t (ofAdd u ^ m)) : K) = (↑(t (ofAdd u)) : K)^m
  rw [map_zpow, Units.val_zpow_eq_zpow_val]

theorem evaluateV (u : I → Fin s → ℤ) (N : ℕ) (A B : Fin J → I → Fin d → ℂ)
    (φ : R s →ₐ[ℂ] K) (i : I) (j : Fin d) :
    φ (V u N A B i j) = evalJac N A B (fun i => φ (vecMon (u i) 1 1)) i j := by
  rw [V,evalJac,map_sum]
  apply sum_congr rfl
  intro k _
  rw [map_add,evaluate_vec φ _ (-_),evaluate_vec φ _ (↑(N * (k.val+1))),
    zpow_neg,zpow_natCast,inv_pow]

theorem prod_fixed : (∏ i : Fin s ⊕ Unit, vecMon (fixedShape i) 1 1) = 1 := by
  have he : ∑ i : Fin s ⊕ Unit, fixedShape i = 0 := by
    rw [Fintype.sum_sum_type]
    funext a
    simp [fixedShape,standard,Finset.sum_apply,Pi.single_apply]
  simp_rw [phase_eq]
  rw [← map_prod,← ofAdd_sum,he,ofAdd_zero,map_one]

theorem phase_standard (i : Fin s) : vecMon (standard i) 1 1 = varT i := by
  rw [phase_eq]
  rfl

end RPH.Sparse
