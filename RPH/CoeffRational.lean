module

public import RPH.Coeff
public import RPH.Linear

@[expose] public section


/-! Rational coefficients and integer bases. -/
noncomputable section
open scoped Classical
open Polynomial IntermediateField
namespace RPH.Coeff
variable {k J : ℕ} {X : ℝ}

theorem space_le (X : ℝ) (A : Fin J → Fin k → ℝ) (h c : ℕ) :
    Module.finrank ℚ (space X A h c) ≤ k := by
  simpa using (space X A h c).finrank_le

theorem good_of_space_zero (A : Fin J → Fin k → ℝ)
    (h0 : ∀ h, space X A h 0 = ⊤) :
    good X A ↔ independent A ∧ Main.below X k := by
  unfold good Main.below
  refine and_congr_right fun _ => ⟨fun H h hh => ?_,fun H h hh c _ => ?_⟩
  · have h' := H h hh 0 hh.1.1
    rw [h0] at h'
    simpa using h'
  · exact (space_le _ _ _ _).trans_lt (H h hh)

def rationalMatrix (A : Fin J → Fin k → ℚ) (j : Fin J) (i : Fin k) : ℝ := A j i

theorem rational_good (X : ℝ) (A : Fin J → Fin k → ℚ) :
    good X (rationalMatrix A) ↔ independent (rationalMatrix A) ∧ Main.below X k := by
  apply good_of_space_zero
  intro h
  apply top_unique
  intro l _
  rw [mem_space]
  intro j
  simp only [mul_zero,pow_zero,mul_one,rationalMatrix]
  exact sum_mem (fun i _ => mul_mem (by simp) (by simp))

theorem rational_independent (A : Fin J → Fin k → ℚ) :
    independent (rationalMatrix A) ↔ LinearIndependent ℚ (fun i => fun j => A j i) := by
  rw [independent,Fintype.linearIndependent_iff,Fintype.linearIndependent_iff]
  have he (g : Fin k → ℚ) :
      (∑ i, g i • fun j => rationalMatrix A j i) = 0 ↔
      (∑ i, g i • fun j => A j i) = 0 := by
    simp only [funext_iff,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,rationalMatrix]
    refine forall_congr' fun j => ?_
    rw [← Rat.cast_inj (α := ℝ)]
    simp [Algebra.smul_def]
  simp only [he]

def positiveCoeffs (J : ℕ) (P : Fin k → Polynomial ℚ) : Fin J → Fin k → ℝ :=
  rationalMatrix (fun j i => (P i).coeff (j.val+1))

theorem rational_polynomial (X : ℝ) (P : Fin k → Polynomial ℚ)
    (hp : ∀ i, (P i).natDegree ≤ J) :
    good X (positiveCoeffs J P) ↔
      LinearIndependent ℚ (fun i : Option (Fin k) => i.elim (1 : Polynomial ℚ) P) ∧
        Main.below X k := by
  rw [positiveCoeffs,rational_good,rational_independent,← Linear.rank_coeff_iff P hp,
    linearIndependent_iff_card_eq_finrank_span,Fintype.card_fin,Matrix.rank_eq_finrank_span_row]
  exact and_congr_left fun _ => eq_comm

theorem integer_base {b : ℕ} (hb : 1 < b) :
    IsLeast {n : ℕ | 0 < n ∧ (Main.Pisot ((b:ℝ)^n) ∨ Main.Salem ((b:ℝ)^n))} 1 ∧
    Main.threshold_rank (b:ℝ) = 1 := by
  let s : ℚ →ₐ[ℚ] ℂ := Algebra.ofId _ _
  have he : s (b:ℚ) = (↑(b:ℝ) : ℂ) := by simp
  have hx : (1:ℝ) < b := by exact_mod_cast hb
  have hr := Edge.lift_norm he hx
  have hn : ¬ Edge.Circle s (b:ℚ) := by
    rintro ⟨σ,hσ⟩
    rw [map_natCast] at hσ
    exact hr.ne' hσ
  have hp : Main.Pisot (b:ℝ) := (Main.types he hx).1.mpr
    ⟨isIntegral_natCast _,fun σ h => (h (map_natCast σ _)).elim,hn⟩
  have hs : ¬ Main.Salem (b:ℝ) := fun h => hn (((Main.types he hx).2.mp h).2.2)
  have hi : ¬ IsIntegral ℤ (b:ℝ)⁻¹ := by
    have hi' : s (b:ℚ)⁻¹ = (↑((b:ℝ)⁻¹) : ℂ) := by simp
    exact mt (Edge.lift_integral hi').mpr (Edge.integer_nonunit hr (b:ℤ) (by simp))
  refine ⟨⟨⟨Nat.one_pos,Or.inl (by simpa using hp)⟩,fun _ h => h.1⟩,?_⟩
  simp only [Main.threshold_rank,ite_eq_right hs,ite_eq_right hi]
  exact minpoly.natDegree_eq_one_iff.mpr ⟨(b:ℚ),by simp⟩

def linear (α : Fin k → ℝ) : Fin 1 → Fin k → ℝ := fun _ => α

theorem linear_center (X : ℝ) (α : Fin k → ℝ) :
    center X (linear α) = fun m i => α i * X ^ m := by
  funext m i
  simp [center,linear]

theorem linear_independent (α : Fin k → ℝ) :
    independent (linear α) ↔ LinearIndependent ℚ α := by
  simp only [independent,linear,Fintype.linearIndependent_iff]
  refine forall_congr' fun g => imp_congr ?_ Iff.rfl
  simp [funext_iff,Finset.sum_apply]

theorem digits {b : ℕ} (hb : 1 < b) (α : Fin k → ℝ) :
    good (b:ℝ) (linear α) ↔ LinearIndependent ℚ
      (fun i : Option (Fin k) => i.elim (1:ℝ) α) := by
  obtain ⟨hm,hr⟩ := integer_base hb
  have hS (l : Fin k → ℚ) : l ∈ space (b:ℝ) (linear α) 1 0 ↔
      ∃ y : ℚ, (y:ℝ) = ∑ i, (l i:ℝ) * α i := by
    have he : adjoin ℚ ({(b:ℝ)} : Set ℝ) = ⊥ :=
      adjoin_simple_eq_bot_iff.mpr (mem_bot.mpr ⟨(b:ℚ),by simp⟩)
    simp [mem_space,linear,he,mem_bot]
  have eq : good (b:ℝ) (linear α) ↔ space (b:ℝ) (linear α) 1 0 = ⊥ := by
    constructor
    · intro H
      have h := H.2 1 hm 0 Nat.one_pos
      rw [pow_one,hr] at h
      exact Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h))
    intro h
    constructor
    · rw [linear_independent,Fintype.linearIndependent_iff]
      intro g hg i
      have hg' : g ∈ space (b:ℝ) (linear α) 1 0 := (hS g).mpr
        ⟨0,by simpa [Algebra.smul_def] using hg.symm⟩
      rw [h,Submodule.mem_bot] at hg'
      exact congrFun hg' i
    intro j hj c hc
    obtain rfl := hj.unique hm
    obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hc)
    rw [pow_one,hr,h]
    simp
  rw [eq,Fintype.linearIndependent_iff]
  constructor
  · intro H g hg
    simp only [Fintype.sum_option,Option.elim_none,Option.elim_some,Algebra.smul_def,
      mul_one] at hg
    have h : (fun i => g (some i)) ∈ space (b:ℝ) (linear α) 1 0 :=
      (hS _).mpr ⟨-g none,by rw [Rat.cast_neg]; exact (neg_eq_of_add_eq_zero_right hg)⟩
    rw [H,Submodule.mem_bot] at h
    have hz (i) : g (some i) = 0 := congrFun h i
    rintro (_ | i)
    · simpa [hz] using hg
    · exact hz i
  · intro H
    apply bot_unique
    intro l hl
    obtain ⟨y,hy⟩ := (hS l).mp hl
    let g := fun i : Option (Fin k) => i.elim (-y) l
    have hg : ∑ i : Option (Fin k), g i • i.elim (1:ℝ) α = 0 := by
      simp [g,Fintype.sum_option,Algebra.smul_def,hy]
    rw [Submodule.mem_bot]
    exact funext fun i => H g hg (some i)

end RPH.Coeff
