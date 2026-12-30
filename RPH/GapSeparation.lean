module

public import RPH.GapConjugates

@[expose] public section


/-! Separation of the characters of every nonconstant mixed product. -/
noncomputable section
open Polynomial RPH.Edge Multiplicative
open scoped Classical
namespace RPH.SimplePrime.Gap

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {x : K} {β : ℝ}
  {k : ℕ} {a : ℕ → Fin k → ℝ} (f : LocalFrame a K)

def modulusAt (σ : K ≃ₐ[ℚ] K) (u : Fin f.s → ℤ) := ‖f.incl (σ (f.value u))‖

omit [IsGalois ℚ K] in
theorem modulusAt_add (σ : K ≃ₐ[ℚ] K) (u v : Fin f.s → ℤ) :
    modulusAt f σ (u+v) = modulusAt f σ u * modulusAt f σ v := by
  have ht : f.value (u+v) = f.value u * f.value v := by
    rw [LocalFrame.value,ofAdd_add,map_mul]
    rfl
  rw [modulusAt,ht,map_mul,map_mul,norm_mul]
  rfl

omit [IsGalois ℚ K] in
theorem modulusAt_zero (σ : K ≃ₐ[ℚ] K) : modulusAt f σ 0 = 1 := by
  simp [modulusAt,LocalFrame.value]

variable (he : f.incl x = (β : ℂ)) (ht : Main.Pisot β ∨ Main.Salem β)
  (hr : 2 < Main.threshold_rank β) {w : Roots x → Fin f.s → ℤ}
  (hw : ∀ i, f.value (w i) = i.val ^ f.M)

include he ht hw in
theorem single_ne_zero (i : Roots x) : w i ≠ 0 := by
  obtain ⟨σ,hσ⟩ := conjugate x i
  have h : 1 < modulusAt f σ.symm (w i) := by
    rw [modulusAt,hw,hσ,map_pow,AlgEquiv.symm_apply_apply,map_pow,norm_pow]
    exact one_lt_pow₀ (lift_norm he (ht.elim (·.1) (·.1))) f.pos.ne'
  intro h'
  rw [h',modulusAt_zero] at h
  exact lt_irrefl _ h

include he ht hw in
theorem single_inj : Function.Injective w := by
  intro i j h
  apply simple_power f.incl he ht _ f.pos
  exact (hw i).symm.trans ((congrArg f.value h).trans (hw j))

include he ht hr hw in
theorem expanding_place {i j : Roots x} (hij : i ≠ j) (hne : i.val * j.val ≠ 1) :
    ∃ σ : K ≃ₐ[ℚ] K, 1 < modulusAt f σ (w i + w j) ∧
      ∀ l, l ≠ i → modulusAt f σ (w l) ≤ 1 := by
  let : Fact (((minpoly ℚ x).map (algebraMap ℚ K)).Splits) := ⟨Normal.splits inferInstance _⟩
  obtain ⟨σ,e,he',h⟩ := Rank.send_root (minpoly.irreducible
    (Algebra.IsIntegral.isIntegral _)) i (principal x)
  have heq : σ i.val = x := by rw [← h,he']; rfl
  have hn : x * (e j).val ≠ 1 := by
    intro h'
    apply hne
    apply σ.injective
    rw [map_mul,map_one,heq,← h]
    exact h'
  have hm := expanding_pair f.incl he ht hr (e j) (he' ▸ e.injective.ne hij.symm) hn
  refine ⟨σ,?_,?_⟩
  · rw [modulusAt_add,modulusAt,modulusAt,hw,hw,map_pow σ,map_pow σ,heq,← h j,
      map_pow,map_pow,norm_pow,norm_pow,← mul_pow]
    exact one_lt_pow₀ hm f.pos.ne'
  intro l hl
  rw [modulusAt,hw,map_pow,← h l,map_pow,norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (root_bound (small f.incl he ht)
    (e l) (he' ▸ e.injective.ne hl))

include he ht hr hw in
theorem pair_ne_zero {i j : Roots x} (hij : i ≠ j) (hne : i.val * j.val ≠ 1) :
    w i + w j ≠ 0 := by
  obtain ⟨σ,h,_⟩ := expanding_place f he ht hr hw hij hne
  intro e
  rw [e,modulusAt_zero] at h
  exact lt_irrefl _ h

include he ht hr hw in
theorem pair_ne_single {i j : Roots x} (hij : i ≠ j) (l : Roots x) :
    w i + w j ≠ w l := by
  intro h
  by_cases hn : i.val * j.val = 1
  · apply single_ne_zero f he ht hw l
    rw [← h]
    apply f.value_injective
    have hm : f.value (w i + w j) = f.value (w i) * f.value (w j) := by
      rw [LocalFrame.value,ofAdd_add,map_mul]
      rfl
    rw [hm,hw,hw,← mul_pow,hn,one_pow]
    simp [LocalFrame.value]
  obtain ⟨σ,hσ,hs⟩ := expanding_place f he ht hr hw hij hn
  have hl : l = i := by
    by_contra hl
    rw [h] at hσ
    exact hσ.not_ge (hs l hl)
  rw [hl] at h
  exact single_ne_zero f he ht hw j (add_eq_left.mp h)

include he ht hr hw in
theorem pair_left {i j k l : Roots x} (hij : i ≠ j) (hne : i.val * j.val ≠ 1)
    (h : w i + w j = w k + w l) : i = k ∨ i = l := by
  obtain ⟨σ,hσ,hs⟩ := expanding_place f he ht hr hw hij hne
  rw [h,modulusAt_add] at hσ
  by_contra! hn
  exact hσ.not_ge ((mul_le_mul (hs k hn.1.symm) (hs l hn.2.symm) (norm_nonneg _) zero_le_one).trans (by simp))

include he ht hr hw in
theorem pair_eq {i j k l : Roots x} (hij : i ≠ j) (hne : i.val * j.val ≠ 1)
    (h : w i + w j = w k + w l) : (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  rcases pair_left f he ht hr hw hij hne h with rfl | rfl
  · exact .inl ⟨rfl,single_inj f he ht hw (add_left_cancel h)⟩
  · rw [add_comm (w k)] at h
    exact .inr ⟨rfl,single_inj f he ht hw (add_left_cancel h)⟩

end RPH.SimplePrime.Gap
