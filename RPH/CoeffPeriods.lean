module

public import RPH.CoeffRank

@[expose] public section


/-! Periodicity of the row spaces and identification of the first exceptional exponent. -/
noncomputable section
open scoped Classical
open Finset IntermediateField Module
namespace RPH.Coeff
variable {k J c h d : ℕ} {X : ℝ} {A : Fin J → Fin k → ℝ}
  {K : Type} [Field K] [NumberField K]

theorem space_mod (hX : 1 < X) (A : Fin J → Fin k → ℝ) (h c : ℕ) :
    space X A h (c % h) = space X A h c := by
  ext l
  rw [mem_space,mem_space]
  refine forall_congr' fun j => ?_
  let r := X ^ h
  let n := (c / h) * (j.val+1)
  have hne : r ^ n ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (zero_lt_one.trans hX).ne')
  have hr : r ^ n ∈ ℚ⟮X^h⟯ := pow_mem (subset_adjoin ℚ _ (Set.mem_singleton _)) _
  have he : X ^ ((j.val+1) * c) = X ^ ((j.val+1) * (c % h)) * (r ^ n) := by
    rw [show r ^ n = X ^ ((j.val+1) * (h * (c / h))) by
      unfold r n
      rw [← pow_mul,mul_comm (j.val+1),mul_assoc],
      ← pow_add,← mul_add,Nat.mod_add_div]
  rw [he,← mul_assoc]
  constructor
  · exact fun hm => mul_mem hm hr
  · intro hm
    simpa only [mul_div_cancel_right₀ _ hne] using div_mem hm hr

namespace Data
open Edge
variable (D : Data X A K)

theorem exceptional_set :
    {n : ℕ | 0 < n ∧ (Main.Pisot (X^n) ∨ Main.Salem (X^n))} =
      {n | Exceptional D.f.incl D.x n} := by
  let := D.f.galois
  ext n
  simp only [Set.mem_ofPred_eq,Exceptional]
  refine and_congr_right fun hn => ?_
  rw [(Main.types (lift_pow D.base n) (one_lt_pow₀ D.large hn.ne')).1,
    (Main.types (lift_pow D.base n) (one_lt_pow₀ D.large hn.ne')).2]
  unfold Edge.Small
  tauto

theorem first (hh : IsLeast {n : ℕ | 0 < n ∧ (Main.Pisot (X^n) ∨ Main.Salem (X^n))} h) :
    IsIntegral ℤ D.x ∧ h = Rank.collapse D.f.incl D.x ∧
    h ∣ D.frame.M ∧ Main.threshold_rank (X^h) = conjugateRank D.f.incl (D.x^h) := by
  let := D.f.galois
  rw [D.exceptional_set] at hh
  obtain ⟨hn,hi,hs⟩ := hh.1
  obtain ⟨_,hint,hd⟩ := (exceptional_iff _ D.nonzero h).mp hh.1
  have he := hh.unique (least_exceptional _ D.nonzero hint (Nat.pos_of_dvd_of_pos hd hn))
  refine ⟨hint,he,D.multiple he hn,?_⟩
  have e := lift_pow D.base h
  have es := (Main.types e (one_lt_pow₀ D.large hn.ne')).2
  rw [and_iff_right hi, and_iff_right (show Small D.f.incl (D.x^h) from hs)] at es
  have ei : D.f.incl (D.x^h)⁻¹ = ((X^h)⁻¹ : ℝ) := by rw [map_inv₀,e,Complex.ofReal_inv]
  unfold Main.threshold_rank conjugateRank
  rw [lift_minpoly e, lift_integral ei]
  simp only [es,Edge.Circle]

end Data
end RPH.Coeff
