module

public import RPH.CriticalGroup
public import RPH.JointModel

@[expose] public section


/-! Independent affine coefficients and branch disjointness for the shifted family. -/
noncomputable section
open Polynomial RPH.Groups
open scoped Classical
namespace RPH.Critical

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem affine_independent (v : Fin n → K) (hi : AlgebraicIndependent ℚ v)
    (c b : Fin n → ℤ) (hc : ∀ i, c i ≠ 0) :
    AlgebraicIndependent ℚ (fun i => (c i:K)*v i + b i) := by
  let f : Params n ℚ →ₐ[ℚ] Params n ℚ := MvPolynomial.aeval (affine c b)
  have hx (i : Fin n) : f (MvPolynomial.X i) = affine c b i := MvPolynomial.aeval_X _ _
  have hf : Function.Injective f := by
    intro p q he
    apply MvPolynomial.funext
    intro z
    let y := fun i => (z i - (b i:ℚ)) / (c i:ℚ)
    have h : (MvPolynomial.eval y).comp f.toRingHom = MvPolynomial.eval z := by
      apply MvPolynomial.ringHom_ext'
      · exact Subsingleton.elim _ _
      intro i
      have hn : (c i:ℚ) ≠ 0 := by exact_mod_cast hc i
      simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,hx,
        affine,map_add,map_mul,map_intCast,MvPolynomial.eval_X,y,mul_div_cancel₀ _ hn,
        sub_add_cancel]
    rw [← h]
    exact congrArg (MvPolynomial.eval y) he
  have he : (MvPolynomial.aeval v).comp f =
      MvPolynomial.aeval (fun i => (c i:K)*v i + b i) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply,hx,affine,map_add,map_mul,map_intCast,MvPolynomial.aeval_X]
  unfold AlgebraicIndependent
  rw [← he]
  exact fun _ _ h => hf (hi h)

def branches (F : K[X]) (c b u : K) : Set K :=
  (fun x => -(F.eval x + b + u) / c) '' {x | F.derivative.eval x = 0}

omit [CharZero K] in
theorem branches_disjoint {F : K[X]} {u w c : K} (b : K) (hc : c ≠ 0)
    (h : Avoid F (w-u)) : Disjoint (branches F c b u) (branches F c b w) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have e := neg_injective ((div_left_inj' hc).mp he)
  exact h x y hx hy (by linear_combination -e)

omit [CharZero K] in
theorem branch_fiber {F : K[X]} {c : K} (hc : c ≠ 0) (b u z : K) :
    z ∈ branches F c b u ↔
      ∃ x, (F + C (c*z+b+u)).eval x = 0 ∧ (F + C (c*z+b+u)).derivative.eval x = 0 := by
  simp only [branches,Set.mem_image,Set.mem_ofPred_eq,eval_add,eval_C,derivative_add,derivative_C,
    add_zero]
  apply exists_congr
  intro x
  rw [div_eq_iff hc,and_comm]
  exact and_congr_left fun _ => ⟨fun h => by linear_combination -h,
    fun h => by linear_combination -h⟩

end RPH.Critical
