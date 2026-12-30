module

public import RPH.SparseTorus

@[expose] public section


/-! The two presentations of the coordinate ring of the torus are
isomorphic over the constants. The isomorphism sends each signed
exponent and the entire product coordinate to the corresponding units. -/
noncomputable section
open scoped Classical
open RPH.Laurent AddMonoidAlgebra Multiplicative
namespace RPH.Sparse
open FreeClosure

variable {s : ℕ} {I : Type}

/-- The exponent group acts by Laurent monomials. -/
def monomialHom (s : ℕ) : Multiplicative (Fin s → ℤ) →* R s where
  toFun u := single (toLex (toLex u.toAdd,toLex 0)) 1
  map_one' := rfl
  map_mul' x y := by rw [single_mul_single,one_mul]; rfl

def varUnit (i : Fin s) : (R s)ˣ :=
  (monomialHom s).toHomUnits (ofAdd (Pi.single i 1))

theorem monomial_recover (x : Exponent s 0) :
    (↑(∏ i, varUnit i ^ atIdx i x) : R s) = single x 1 := by
  have hu : ∑ i, atIdx i x • (Pi.single i 1 : Fin s → ℤ) = ofLex (ofLex x).1 := by
    simp_rw [← Pi.single_smul', zsmul_eq_mul, mul_one]
    funext i
    rw [Finset.sum_apply]
    exact Fintype.sum_pi_single i (fun j => atIdx j x)
  unfold varUnit
  simp_rw [← map_zpow, ← ofAdd_zsmul]
  rw [← map_prod,← ofAdd_sum,hu]
  change single (toLex ((ofLex x).1, toLex 0)) 1 = _
  congr 1
  exact ofLex.injective (Prod.ext rfl (Subsingleton.elim _ _))

def chartChar (s : ℕ) : Multiplicative (Exponent s 0) →* (FreeClosure.A s)ˣ where
  toFun x := ∏ i, Y i ^ atIdx i x.toAdd
  map_one' := by change (∏ i : Fin s, Y i ^ (0 : ℤ)) = 1; simp
  map_mul' x y := by
    change (∏ i, Y i ^ (atIdx i x.toAdd + atIdx i y.toAdd)) = _
    simp only [zpow_add,Finset.prod_mul_distrib]

def chartMap (s : ℕ) : R s →ₐ[ℂ] FreeClosure.A s :=
  lift ℂ (FreeClosure.A s) _ ((Units.coeHom _).comp (chartChar s))

theorem chart_single (x : Exponent s 0) (c : ℂ) :
    chartMap s (single x c) = algebraMap ℂ _ c * ↑(∏ i, Y i ^ atIdx i x) := by
  rw [chartMap,lift_single,Algebra.smul_def]
  rfl

theorem chart_mono (i : Fin s) (e : ℤ) (c : ℂ) :
    chartMap s (mono i e c) = algebraMap ℂ _ c * ↑(Y i ^ e) := by
  rw [mono,chart_single]
  have h : (∏ j, Y j ^ (Pi.single i e : Fin s → ℤ) j) = Y i ^ e := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  exact congrArg (fun t : (FreeClosure.A s)ˣ => algebraMap ℂ (FreeClosure.A s) c * ↑t) h

theorem chart_var (i : Fin s) : push (chartMap s) (varUnit i) = Y i := by
  apply Units.ext
  change chartMap s (mono i 1 1) = ↑(Y i)
  rw [chart_mono,map_one,zpow_one,one_mul]

theorem chart_retract (s : ℕ) :
    (chartMap s).comp (atUnits varUnit) = AlgHom.id ℂ (FreeClosure.A s) := by
  apply units_ext
  intro i
  rw [push_comp,atUnits_Y,chart_var]
  rfl

theorem chart_section (s : ℕ) :
    (atUnits varUnit).comp (chartMap s) = AlgHom.id ℂ (R s) := by
  apply (lift ℂ (R s) (Exponent s 0)).symm.injective
  apply MonoidHom.ext
  intro x
  rw [lift_symm_apply,lift_symm_apply,AlgHom.comp_apply,AlgHom.id_apply,chart_single,map_one,one_mul]
  change (↑(push (atUnits varUnit) (∏ i, Y i ^ atIdx i x.toAdd)) : R s) = _
  rw [map_prod]
  simp only [map_zpow,atUnits_Y]
  exact monomial_recover _

def torusEquiv (s : ℕ) : R s ≃ₐ[ℂ] FreeClosure.A s :=
  AlgEquiv.ofAlgHom (chartMap s) (atUnits varUnit) (chart_retract s) (chart_section s)

theorem chart_diag (s : ℕ) (m : ℤ) : chartMap s (diag s m) = dprod s m := by
  rw [diag,chart_single,map_one,one_mul]
  change (↑(∏ i : Fin s, Y i ^ m) : FreeClosure.A s) = _
  rw [Finset.prod_zpow]
  rfl

theorem chart_rows (E : I → ℕ) (A B : I → Fin s → ℂ) :
    chartMap s ∘ rows E A B = drows E A B := by
  funext j
  rw [Function.comp_apply,rows,drows]
  split
  · exact chart_diag _ _
  · rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [jac,map_add,chart_mono,chart_mono,zpow_neg,zpow_natCast]

end RPH.Sparse
