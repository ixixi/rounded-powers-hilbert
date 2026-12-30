module

public import RPH.JointDirect
public import RPH.Small

@[expose] public section

/-! Height control for a product with moving integer corrections. -/
noncomputable section
open Polynomial RPH.Groups RPH.Bounds Filter Height
open scoped Classical
namespace RPH.Joint

variable {I : Type} [Fintype I] {k : ℕ}

def template (d : I → ℕ) (hd : ∀ i, 2 ≤ d i ∧ d i ≤ k) (c : Coeff) :
    Template k (Σ i, Fin (d i)) :=
  ∏ i, monicFamily fun a : Fin (d i) =>
    (c (d i) a : MvPolynomial (Fin k) (ZPoly (Σ i, Fin (d i)))) *
      MvPolynomial.X (a.castLE (hd i).2) + MvPolynomial.C (MvPolynomial.X ⟨i,a⟩)

def entry (d : I → ℕ) (b : Coeff) (u : I → ℤ) (t : Σ i, Fin (d i)) : ℚ :=
  (offset (b (d t.1)) (u t.1) t.2 : ℚ)

theorem instantiate (d : I → ℕ) (hd : ∀ i, 2 ≤ d i ∧ d i ≤ k)
    (c b : Coeff) (u : I → ℤ) :
    applyAt (template d hd c) (entry d b u) = ∏ i, factors d hd c b u i := by
  rw [applyAt,template,Polynomial.map_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp [monic_map,factors,factor,ev,entry]

theorem positive_degree [Nonempty I] (d : I → ℕ) (hd : ∀ i, 2 ≤ d i ∧ d i ≤ k)
    (c b : Coeff) (u : I → ℤ) : 1 ≤ (∏ i, factors d hd c b u i).natDegree := by
  have h1 (t) : 0 < d t := by have := (hd t).1; omega
  have hm (i) : (factors d hd c b u i).Monic ∧ (factors d hd c b u i).natDegree = d i :=
    factor_shape _ (h1 _) _ _
  rw [natDegree_prod_of_monic _ _ fun i _ => (hm i).1]
  exact Finset.sum_pos (fun i _ => (hm i).2.symm ▸ h1 i) Finset.univ_nonempty

theorem uniform_entry [Nonempty I] {a : Fin k → ℝ} (U : Uniform a)
    (d : I → ℕ) (hd : ∀ i, 2 ≤ d i ∧ d i ≤ k) (c : Coeff)
    (hc : ∀ i t, c (d i) t ≠ 0) (B : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop, ∀ (b : Coeff) (u : I → ℤ), Distinct d u →
      (∀ t, logHeight₁ (entry d b u t) ≤ B + ε*m) →
      Direct d (fun i => specialize (factors d hd c b u i) (floorSeq a m)) := by
  let T := template d hd c
  obtain ⟨A,hA,hH⟩ := height_bound T
  obtain ⟨δ,hδ,N,_,hN⟩ := U 1 (deg T + 1) le_rfl (Nat.succ_pos _)
  let ε := δ/2/(A+1)
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨ε,he,?_⟩
  filter_upwards [eventually_ge_atTop N,
    eventual_linear_bound (A*(max B 0 + 1) + logDisc ℚ) (half_pos hδ)] with m hm hl
  intro b u hu hb
  let F := ∏ i, factors d hd c b u i
  have hT : applyAt T (entry d b u) = F := instantiate _ _ _ _ _
  have hdg : totalDegree F ≤ deg T := hT ▸ degree_bound T (entry d b u)
  have h0 : 0 ≤ max B 0 + ε*m := add_nonneg (le_max_right _ _) (by positivity)
  have hh := hH ℚ (entry d b u) _ h0 (fun t =>
    (hb t).trans (add_le_add_left (le_max_left B 0) _))
  rw [hT,Module.finrank_self,Nat.cast_one,div_one] at hh
  have hl' : (A+1) * (ε*m) = δ/2*m := by
    rw [← mul_assoc,show (A+1)*ε = δ/2 from mul_div_cancel₀ _ (by positivity)]
  refine direct_at d hd c b u hc hu _ (hN m hm _ ℚ F
    ⟨by simp,positive_degree _ _ _ _ _,natDegree_le_totalDegree F,hdg.trans (Nat.le_succ _),
      generic_sep d hd c b u hc hu⟩ ?_)
  rw [cost,logError_floor]
  linarith [show 0 ≤ ε*m by positivity]

end RPH.Joint
