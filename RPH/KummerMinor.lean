module

public import RPH.KummerField

@[expose] public section


/-! Selection of a nonzero maximal minor over the integers, or
a primitive integral relation when there is no such minor. -/
noncomputable section
open scoped Classical
open Matrix
namespace RPH.Kummer
variable {s : ℕ} {ι : Type}

theorem separating_row (A : Matrix ι (Fin (s+1)) ℤ) (B : Matrix (Fin s) (Fin (s+1)) ℤ)
    (h : ∀ u, A *ᵥ u = 0 → u = 0)
    (hb : ∀ u, B *ᵥ u = 0 → u 0 = 0 → u = 0) :
    ∃ i, ∀ v, B *ᵥ v = 0 → (A *ᵥ v) i = 0 → v = 0 := by
  by_cases hu : ∃ u ≠ 0, B *ᵥ u = 0
  · obtain ⟨u,hu,he⟩ := hu
    have hi : A *ᵥ u ≠ 0 := mt (h _) hu
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hi
    refine ⟨i,fun v hv hvi => hb _ hv ?_⟩
    have hw : u 0 • v - v 0 • u = 0 := hb _ (by
      rw [mulVec_sub,mulVec_smul,mulVec_smul,he,hv,smul_zero,smul_zero,sub_zero])
      (by simp [mul_comm])
    have hw' := congrArg A.mulVec hw
    rw [mulVec_sub,mulVec_smul,mulVec_smul,mulVec_zero] at hw'
    have h0 := congrFun hw' i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hvi, mul_zero,
      zero_sub, Pi.zero_apply, neg_eq_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_right hi
  have : Nonempty ι := by
    by_contra! he
    have := h (fun _ => 1) (by ext i; exact isEmptyElim i)
    exact one_ne_zero (congrFun this 0)
  obtain ⟨i⟩ := this
  exact ⟨i,fun v hv _ => by_contra fun h0 => hu ⟨v,h0,hv⟩⟩

theorem select_rows (A : Matrix ι (Fin s) ℤ) (h : ∀ u, A *ᵥ u = 0 → u = 0) :
    ∃ f : Fin s → ι, (A.submatrix f id).det ≠ 0 := by
  induction s with
  | zero => exact ⟨Fin.elim0,by rw [det_isEmpty]; exact one_ne_zero⟩
  | succ s ih =>
    have sub : ∀ u, A.submatrix id Fin.succ *ᵥ u = 0 → u = 0 := by
      intro u hu
      have h1 : A *ᵥ (vecCons 0 u) = 0 := by
        funext i
        change A i ⬝ᵥ vecCons 0 u = 0
        rw [dotProduct_cons,mul_zero,zero_add]
        exact congrFun hu i
      funext i
      exact congrFun (h _ h1) i.succ
    obtain ⟨f,hf⟩ := ih _ sub
    let B := A.submatrix f id
    have hb : ∀ v, B *ᵥ v = 0 → v 0 = 0 → v = 0 := by
      intro v hv h0
      have h1 : (A.submatrix id Fin.succ).submatrix f id *ᵥ vecTail v = 0 := by
        funext i
        have he := congrFun hv i
        change A (f i) ⬝ᵥ v = 0 at he
        rw [dotProduct, Fin.sum_univ_succ,h0,mul_zero,zero_add] at he
        exact he
      have h2 := eq_zero_of_mulVec_eq_zero hf h1
      funext i
      exact Fin.cases h0 (fun j => congrFun h2 j) i
    obtain ⟨i,h1⟩ := separating_row A B h hb
    refine ⟨vecCons i f,fun he => ?_⟩
    obtain ⟨u,hu,hz⟩ := exists_mulVec_eq_zero_iff.mpr he
    exact hu (h1 _ (funext fun j => congrFun hz j.succ) (congrFun hz 0))

theorem primitive_relation (A : Matrix ι (Fin s) ℤ) (h : ∃ u ≠ 0, A *ᵥ u = 0) :
    ∃ u ≠ 0, A *ᵥ u = 0 ∧ ∀ n : ℕ, 1 < n → ¬ ∃ v, u = n • v := by
  obtain ⟨u,hu,hz⟩ := h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  have e : ∃ k : ℕ, ∃ v, A *ᵥ v = 0 ∧ v i ≠ 0 ∧ (v i).natAbs = k :=
    ⟨_,u,hz,hi,rfl⟩
  obtain ⟨v,hv,h0,hk⟩ := Nat.find_spec e
  refine ⟨v,fun h => h0 (congrFun h i),hv,?_⟩
  rintro n hn ⟨w,rfl⟩
  rw [mulVec_smul] at hv
  have hw : A *ᵥ w = 0 :=
    (smul_right_injective _ (by omega : n ≠ 0)) (hv.trans (smul_zero _).symm)
  rw [Pi.smul_apply,nsmul_eq_mul] at h0 hk
  have hw' : w i ≠ 0 := fun h => h0 (by rw [h,mul_zero])
  have hle := Nat.find_min' e (m := (w i).natAbs) ⟨w,hw,hw',rfl⟩
  rw [← hk,Int.natAbs_mul,Int.natAbs_natCast] at hle
  exact (not_lt.mpr hle) (by simpa using Nat.mul_lt_mul_of_pos_right hn (Int.natAbs_pos.mpr hw'))

end RPH.Kummer
