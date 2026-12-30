module

public import RPH.CriticalSmall

@[expose] public section


/-! A separating polynomial for the reciprocal-pair case, defined over ℚ. -/
noncomputable section
open Polynomial
namespace RPH.Critical

variable {d : ℕ}

def pairPoly (d : ℕ) : Params (d-1) ℚ :=
  pairGuard d (form d MvPolynomial.X)

theorem pairPoly_test {K : Type} [Field K] [CharZero K] [IsAlgClosed K] (hd : 2 ≤ d)
    (v : Fin (d-1) → K) :
    MvPolynomial.aeval v (pairPoly d) ≠ 0 ↔ Pair (form d v) := by
  change (MvPolynomial.aeval v).toRingHom (pairPoly d) ≠ 0 ↔ _
  rw [pairPoly,pairGuard_map,form_map]
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.aeval_X]
  exact pairGuard_test hd (form_degree hd _)

theorem pairPoly_ne (hd : 2 ≤ d) : pairPoly d ≠ 0 := by
  have hv := pairPoly_test hd (single d ((1:ℂ)/2))
  rw [single_form hd] at hv
  intro he
  exact hv.mpr (pair_witness hd (by norm_num) (by norm_num)) (by rw [he,map_zero])

theorem pair {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (hd : 2 ≤ d) (v : Fin (d-1) → K) (hv : MvPolynomial.aeval v (pairPoly d) ≠ 0) :
    let F := form d v
    F.natDegree = d ∧ F.derivative.natDegree = d-1 ∧ Pair F ∧
      {x | F.derivative.eval x = 0}.ncard = d-1 ∧
      (F.eval '' {x | F.derivative.eval x = 0}).ncard = d-1 := by
  have hf := (pairPoly_test hd v).mp hv
  have he : (form d v).derivative.natDegree = d-1 := by rw [natDegree_derivative,form_degree hd]
  exact ⟨form_degree hd v,he,hf,simple_count hf.1 he⟩

theorem ordinary {I K : Type} [Field K] {F : K[X]} {t : K}
    (h₁ : t ≠ F.eval 2) (h₂ : t ≠ F.eval (-2)) (w : I → K) (hw : ∀ i, F.eval (w i) = t) :
    (∀ i, w i ≠ 2) ∧ (∀ i, w i ≠ -2) :=
  ⟨fun i h => h₁ ((hw i).symm.trans (congrArg F.eval h)),
    fun i h => h₂ ((hw i).symm.trans (congrArg F.eval h))⟩

end RPH.Critical
