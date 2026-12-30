module

public import RPH.WeightedTranslation
public import RPH.Weight

@[expose] public section


/-! The two largest affine degrees of a translated Laurent polynomial. -/
noncomputable section
open RPH.Laurent RPH.GenericJet RPH.GenericTranslation RPH.GenericLaurent
open RPH.WeightedTranslation AddMonoidAlgebra
open scoped Classical
namespace RPH.WeightedCoefficient
variable {s l : ℕ} {E : Type} [Field E] {T : Finset (Fin s → ℤ)}
    (q : ↥T → Fin l → E)

theorem term_single (t u : Fin s → ℤ) (J I : Fin l → ℕ) (a : E) :
    term (single (exponent t J) a) u I = if (u,I) = (t,J) then a else 0 := by
  rw [term,coeff_single,Finsupp.single_apply]
  have he : exponent t J = exponent u I ↔ (u,I) = (t,J) := by
    constructor
    · intro h
      exact congrArg (fun e : Exponent s l => (ofLex (ofLex e).1,ofLex (ofLex e).2)) h.symm
    · rintro h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      rfl
  simp only [he]

theorem term_add (F G : RingOf E s l) (u : Fin s → ℤ) (I : Fin l → ℕ) :
    term (F + G) u I = term F u I + term G u I := rfl

theorem term_smul (a : E) (F : RingOf E s l) (u : Fin s → ℤ) (I : Fin l → ℕ) :
    term (a • F) u I = a * term F u I := rfl

theorem term_sum {A : Type} (U : Finset A) (F : A → RingOf E s l) (u : Fin s → ℤ)
    (I : Fin l → ℕ) : term (∑ j ∈ U, F j) u I = ∑ j ∈ U, term (F j) u I := by
  simp only [term,coeff_sum,Finsupp.finsetSum_apply]

theorem mix_top (t u : Fin s → ℤ) (A J I : Fin l → ℕ) (h : size (A+J) ≤ size I + 1) :
    term (mix (-q) (torusMon E l) (affineMon E s) t A J) u I =
      term (single (exponent t (A+J)) (1:E)) u I + part q t (A+J) J (u,I) := by
  induction J using WellFounded.induction (measure size).wf generalizing A t with
  | h J ih =>
    by_cases hJ : 0 < size J
    case neg =>
      have hz : J = 0 := by
        funext i
        exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := J) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)).trans (Nat.le_of_not_gt hJ))
      subst J
      have hm : mix (-q) (torusMon E l) (affineMon E s) t A 0 =
          single (exponent t A) 1 := by
        simpa only [mix,mon,powProduct,Pi.zero_apply,pow_zero,Finset.prod_const_one,mul_one]
          using mon_eq E t A
      rw [hm]
      simp [part]
    obtain ⟨j,J',_,rfl⟩ := predecessor hJ
    have hlt : size J' < size (J' + Pi.single j 1) := by rw [size_add];omega
    let D := A + J'
    have hD : A + (J' + Pi.single j 1) = D + Pi.single j 1 := (add_assoc _ _ _).symm
    have hD' : A + Pi.single j 1 + J' = D + Pi.single j 1 := add_right_comm _ _ _
    rw [hD,size_add] at h
    have hd : size D ≤ size I := by omega
    have h₁ := ih J' hlt t (A + Pi.single j 1) (by rw [hD',size_add]; exact h)
    rw [hD'] at h₁
    have h₂ (e : ↥T) :
        term (mix (-q) (torusMon E l) (affineMon E s) (t+e.val) A J') u I =
          if (u,I) = (t+e.val,D) then (1:E) else 0 := by
      rw [ih J' hlt _ _ (show size D ≤ size I + 1 by omega)]
      rw [part_zero q _ _ _ _ (show size I + 1 ≠ size D by omega),add_zero,term_single]
    rw [mix_step (-q) _ (torus_mul E l),hD,part_step]
    simp only [Pi.neg_apply,neg_smul,Finset.sum_neg_distrib,sub_neg_eq_add,term_add,term_sum,
      term_smul,h₁,h₂,mul_ite,mul_one,mul_zero,add_assoc]

theorem part_grad (t u : Fin s → ℤ) (J I : Fin l → ℕ) (a : E) :
    a * part q t J J (u,I) =
      ∑ e : ↥T, grad (single (exponent t J) a) (u-e.val) I (q e) := by
  rw [part,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp only [grad,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.proj_apply,
    term_single,Prod.mk.injEq,sub_eq_iff_eq_add]
  by_cases hu : u = t + e.val
  · simp only [hu,ite_true,true_and,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hI : J = I + Pi.single i 1
    · simp [hI];ring
    · simp [hI,Ne.symm hI]
  · simp [hu]

theorem single_top (t u : Fin s → ℤ) (J I : Fin l → ℕ) (a : E) (h : size J ≤ size I + 1) :
    term (translate q (single (exponent t J) a)) u I =
      term (single (exponent t J) a) u I +
        ∑ e : ↥T, grad (single (exponent t J) a) (u-e.val) I (q e) := by
  have hm : translate q (single (exponent t J) a) =
      a • mix (-q) (torusMon E l) (affineMon E s) t 0 J := by
    rw [translate_apply,forward,eval_single,Algebra.smul_def]
    simp only [mon,mix,powProduct,Pi.zero_apply,pow_zero,Finset.prod_const_one,mul_one]
    rfl
  rw [hm,term_smul,mix_top q t u 0 J I (by rwa [zero_add]),zero_add,mul_add,part_grad]
  simp only [term_single,mul_ite,mul_one,mul_zero]

theorem layers (F : RingOf E s l) (u : Fin s → ℤ) (I : Fin l → ℕ)
    (h : ∀ t J, term F t J ≠ 0 → size J ≤ size I + 1) :
    term (translate q F) u I = term F u I + ∑ e : ↥T, grad F (u-e.val) I (q e) := by
  let U := F.coeff.support
  have hs : F = ∑ x ∈ U, single x (F.coeff x) := (sum_coeff_single _).symm
  have h₁ : ∀ x ∈ U, term (translate q (single x (F.coeff x))) u I =
      term (single x (F.coeff x)) u I +
        ∑ e : ↥T, grad (single x (F.coeff x)) (u-e.val) I (q e) := by
    intro x hx
    let t := ofLex (ofLex x).1
    let J := ofLex (ofLex x).2
    exact single_top q t u J I (F.coeff x) (h t J (Finsupp.mem_support_iff.mp hx))
  have h₂ (t : Fin s → ℤ) (y : Fin l → E) :
      (∑ x ∈ U, grad (single x (F.coeff x)) t I y) = grad F t I y := by
    simp only [grad,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.proj_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul,← Finset.mul_sum,← term_sum,← hs]
  calc
    _ = ∑ x ∈ U, term (translate q (single x (F.coeff x))) u I := by
      conv_lhs => rw [hs,map_sum,term_sum]
    _ = _ := by
      rw [Finset.sum_congr rfl h₁,Finset.sum_add_distrib,← term_sum,← hs,Finset.sum_comm]
      simp only [h₂]

theorem highest (F : RingOf E s l) (u : Fin s → ℤ) (I : Fin l → ℕ)
    (h : ∀ t J, term F t J ≠ 0 → size J ≤ size I) :
    term (translate q F) u I = term F u I := by
  have he (t : Fin s → ℤ) (i : Fin l) : term F t (I + Pi.single i 1) = 0 := by
    by_contra hn
    have hm := h _ _ hn
    rw [size_add] at hm
    omega
  rw [layers q F u I (fun t J hJ => (h t J hJ).trans (by omega))]
  simp [grad,he]

end RPH.WeightedCoefficient
