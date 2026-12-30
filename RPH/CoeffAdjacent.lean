module

public import RPH.CoeffDegree

@[expose] public section


/-! Adjacent time indices. -/
noncomputable section
open scoped Classical
open IntermediateField Module
namespace RPH.Coeff
variable {k h : ℕ} {X : ℝ}

theorem projection (hX : 1 < X) (ha : IsAlgebraic ℚ X) (hm : First X h) :
    ∃ P : ℝ →ₗ[ℚ⟮X^h⟯] ℝ, (∀ x ∈ ℚ⟮X^h⟯, P x = x) ∧
      ∀ n : ℕ, P (X^n) = if h ∣ n then X^n else 0 := by
  let F := ℚ⟮X^h⟯
  have hh : 0 < h := hm.1.1
  have hi : LinearIndependent F (fun i : Fin h => X ^ i.val) :=
    (linearIndependent_pow (K := F) X).comp
      (Fin.castLE (relative_degree hX ha hm).ge) (Fin.castLE_injective _)
  let v : Fin h → ℝ := fun i => X ^ i.val
  let S := Submodule.span F (Set.range v)
  let i₀ : Fin h := ⟨0,hh⟩
  let p : S →ₗ[F] ℝ :=
    (Algebra.linearMap F ℝ).comp ((Finsupp.lapply i₀).comp hi.repr)
  obtain ⟨P,hP⟩ := p.exists_extend
  have hp (i : Fin h) : P (X ^ i.val) = if i = i₀ then 1 else 0 := by
    let x : S := ⟨v i,Submodule.subset_span (Set.mem_range_self _)⟩
    have he := LinearMap.congr_fun hP x
    change P (X ^ i.val) = algebraMap F ℝ ((hi.repr x) i₀) at he
    rw [he,hi.repr_eq_single i x rfl,Finsupp.single_apply]
    split <;> simp
  have hp₁ : P 1 = 1 := by simpa [i₀] using hp i₀
  have hw (x : ℝ) (hx : x ∈ F) : P x = x := by
    let b : F := ⟨x,hx⟩
    have he : x = b • (1 : ℝ) := by simp [Algebra.smul_def,b]
    calc
      P x = P (b • (1 : ℝ)) := congrArg _ he
      _ = x := by rw [map_smul,hp₁,← he]
  refine ⟨P,hw,fun n => ?_⟩
  split
  next hd => exact hw _ ((power_mem_iff hX ha hm n).mpr hd)
  next hd =>
    let i : Fin h := ⟨n%h,Nat.mod_lt _ hh⟩
    have hn : i ≠ i₀ := fun e => hd (Nat.dvd_of_mod_eq_zero (congrArg Fin.val e))
    let b : F := ⟨(X^h)^(n/h),pow_mem (mem_adjoin_simple_self _ _) _⟩
    have he : X^n = b • X^i.val := by
      change X^n = (X^h)^(n/h) * X^(n%h)
      rw [← pow_mul,← pow_add,Nat.div_add_mod]
    rw [he,map_smul,hp,ite_eq_right hn,smul_zero]

def adjacent (X : ℝ) (k : ℕ) := linear (fun i : Fin k => X^i.val)

theorem adjacent_center (X : ℝ) (k : ℕ) :
    center X (adjacent X k) = fun m i => X ^ (m + i.val) := by
  rw [adjacent,linear_center]
  funext m i
  rw [pow_add,mul_comm]

theorem adjacent_space (hX : 1 < X) (ha : IsAlgebraic ℚ X) (hm : First X h)
    (hk : k ≤ (minpoly ℚ X).natDegree) (c : ℕ) (l : Fin k → ℚ) :
    l ∈ space X (adjacent X k) h c ↔ ∀ i : Fin k, ¬ h ∣ c + i.val → l i = 0 := by
  have hs : l ∈ space X (adjacent X k) h c ↔
      ∑ i : Fin k, l i • X^(c + i.val) ∈ ℚ⟮X^h⟯ := by
    simp [mem_space,adjacent,linear,Algebra.smul_def,Finset.sum_mul,pow_add,mul_assoc,
      mul_comm (X^c)]
  rw [hs]
  constructor
  · intro hl
    obtain ⟨P,hP,hv⟩ := projection hX ha hm
    let g (i : Fin k) := if h ∣ c + i.val then (0 : ℚ) else l i
    have he : ∑ i, g i • X ^ i.val = 0 := by
      apply (mul_right_injective₀ (pow_ne_zero c (zero_lt_one.trans hX).ne'))
      dsimp only
      rw [mul_zero]
      have hz := hP _ hl
      change (P.restrictScalars ℚ) _ = _ at hz
      rw [← sub_eq_zero.mpr hz.symm,Finset.mul_sum,map_sum,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul,LinearMap.restrictScalars_apply,hv]
      by_cases hd : h ∣ c + i.val
      · simp [g,hd]
      · simp [g,hd,pow_add]
    intro i hi
    simpa [g,hi] using Fintype.linearIndependent_iff.mp ((powers_independent ha k).mpr hk) g he i
  · intro hl
    apply sum_mem
    intro i _
    by_cases hd : h ∣ c + i.val
    · rw [Algebra.smul_def]
      exact mul_mem (by simp) ((power_mem_iff hX ha hm _).mpr hd)
    · simp [hl i hd]

theorem coordinate_rank (S : Submodule ℚ (Fin k → ℚ)) (p : Fin k → Prop) [DecidablePred p]
    (hs : ∀ l, l ∈ S ↔ ∀ i, ¬ p i → l i = 0) :
    finrank ℚ S = Fintype.card {i // p i} := by
  let f : S →ₗ[ℚ] ({i // p i} → ℚ) := (LinearMap.funLeft ℚ ℚ Subtype.val).comp S.subtype
  have hi : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    funext i
    by_cases h : p i
    · exact congrFun e ⟨i,h⟩
    rw [(hs _).mp x.property i h,(hs _).mp y.property i h]
  have hu : Function.Surjective f := by
    intro x
    let y (i : Fin k) := if h : p i then x ⟨i,h⟩ else 0
    refine ⟨⟨y,(hs y).mpr fun i hi => by simp [y,hi]⟩,?_⟩
    funext i
    change y i = _
    simp [y,i.property]
  exact (LinearEquiv.ofBijective f ⟨hi,hu⟩).finrank_eq.trans (finrank_pi _)

theorem adjacent_rank (hX : 1 < X) (ha : IsAlgebraic ℚ X) (hm : First X h)
    (hk : k ≤ (minpoly ℚ X).natDegree) (c : ℕ) :
    finrank ℚ (space X (adjacent X k) h c) = Fintype.card {i : Fin k // h ∣ c + i.val} :=
  coordinate_rank _ (fun i => h ∣ c + i.val) (adjacent_space hX ha hm hk c)

theorem count_iff (hh : 0 < h) (k n : ℕ) :
    (∀ c < h, Fintype.card {i : Fin k // h ∣ c + i.val} ≤ n) ↔ k ≤ h * n := by
  constructor
  · intro H
    by_contra! hn
    let f (i : Fin (n+1)) : {i : Fin k // h ∣ 0 + i.val} :=
      ⟨⟨h * i.val,lt_of_le_of_lt (Nat.mul_le_mul_left h (Nat.le_of_lt_succ i.isLt)) hn⟩,
       by simp⟩
    have hi : Function.Injective f := by
      intro i j e
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hh (congrArg (fun a => a.val.val) e))
    have hle := (Fintype.card_le_of_injective _ hi).trans (H 0 hh)
    rw [Fintype.card_fin] at hle
    omega
  · intro H c _
    let f (i : {i : Fin k // h ∣ c + i.val}) : Fin n :=
      ⟨i.val.val / h, (Nat.div_lt_iff_lt_mul hh).mpr
        (i.val.isLt.trans_le (H.trans_eq (Nat.mul_comm _ _)))⟩
    have hi : Function.Injective f := by
      intro i j e
      have ed : i.val.val / h = j.val.val / h := congrArg Fin.val e
      have em : i.val.val % h = j.val.val % h := Nat.ModEq.add_left_cancel' c
        ((Nat.modEq_zero_iff_dvd.mpr i.property).trans (Nat.modEq_zero_iff_dvd.mpr j.property).symm)
      apply Subtype.ext
      apply Fin.ext
      exact (Nat.div_add_mod _ h).symm.trans
        ((congrArg₂ (fun x y => h*x+y) ed em).trans (Nat.div_add_mod _ h))
    exact (Fintype.card_le_of_injective _ hi).trans_eq (Fintype.card_fin _)

theorem adjacent_infinite (ha : IsAlgebraic ℚ X) (hn : ∀ h, ¬ First X h) (k : ℕ) :
    good X (adjacent X k) ↔ k ≤ (minpoly ℚ X).natDegree := by
  rw [good,adjacent,linear_independent,powers_independent ha]
  exact and_iff_left fun h hm => (hn h hm).elim

theorem adjacent_finite (hX : 1 < X) (ha : IsAlgebraic ℚ X) (hm : First X h)
    (hk : 0 < k) :
    good X (adjacent X k) ↔ k ≤ h * (Main.threshold_rank (X^h) - 1) := by
  have hh : 0 < h := hm.1.1
  have he : independent (adjacent X k) ↔ k ≤ (minpoly ℚ X).natDegree :=
    (linear_independent _).trans (powers_independent ha k)
  constructor
  · intro H
    rw [← count_iff hh]
    intro c hc
    have h := H.2 _ hm c hc
    rw [adjacent_rank hX ha hm (he.mp H.1)] at h
    omega
  · intro H
    have hr : Main.threshold_rank (X^h) ≤ (minpoly ℚ (X^h)).natDegree := by
      dsimp only [Main.threshold_rank]
      split_ifs <;> omega
    have hb : k ≤ (minpoly ℚ X).natDegree := by
      rw [degree hX ha hm]
      exact H.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _ |>.trans hr))
    refine ⟨he.mpr hb,fun n hn c hc => ?_⟩
    obtain rfl := hn.unique hm
    rw [adjacent_rank hX ha hm hb]
    have hl := (count_iff hh _ _).mpr H c hc
    have hu := Nat.pos_of_mul_pos_left (hk.trans_le H)
    omega

end RPH.Coeff
