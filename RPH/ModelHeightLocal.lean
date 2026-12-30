module

public import RPH.ModelHeightCoordinates

@[expose] public section


/-! Outside contributions of the local equations. The reduced boundary
contributes exactly zero when the coordinate reductions are interior. -/
noncomputable section
open Filter NumberField RPH.Box
open scoped Classical
namespace RPH.ModelHeight
variable {K : Type} [Field K] [NumberField K]

def away (S : Finset (FinitePlace K)) (h : FinitePlace K → ℝ) :=
  (∑ᶠ v, h v) - ∑ v ∈ S, h v

theorem away_sum {S T : Finset (FinitePlace K)} (hs : S ⊆ T)
    {h : FinitePlace K → ℝ} (ht : Function.support h ⊆ T) :
    away S h = ∑ v ∈ T \ S, h v := by
  rw [away,finsum_eq_sum_of_support_subset _ ht,← Finset.sum_sdiff hs,add_sub_cancel_right]

theorem away_nonneg (S : Finset (FinitePlace K)) {h : FinitePlace K → ℝ}
    (hf : Function.HasFiniteSupport h) (hn : ∀ v ∉ S, 0 ≤ h v) : 0 ≤ away S h := by
  let T := S ∪ hf.toFinset
  have hs : S ⊆ T := Finset.subset_union_left
  have ht : Function.support h ⊆ T := fun v hv =>
    Finset.mem_union_right _ (hf.mem_toFinset.mpr hv)
  rw [away_sum hs ht]
  exact Finset.sum_nonneg fun v hv => hn v (Finset.mem_sdiff.mp hv).2

theorem local_pole (v : FinitePlace K) (x e b d : K) (C D : ℕ)
    (he : 0 < v e) (he' : v e ≤ 1) (hb : 0 < v b) (hb' : v b ≤ 1) (hd : v d = 1)
    (hr : v (x * e ^ C * b * d ^ D) ≤ 1) :
    Real.posLog (v x) ≤ C * (-Real.log (v e)) + (-Real.log (v b)) := by
  by_cases h : v x ≤ 1
  · rw [(Real.posLog_eq_zero_iff _).mpr (by rwa [abs_of_nonneg (show 0 ≤ v x from v.val.nonneg _)])]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (neg_nonneg.mpr (Real.log_nonpos he.le he'))) (neg_nonneg.mpr (Real.log_nonpos hb.le hb'))
  have hx : 0 < v x := zero_lt_one.trans (lt_of_not_ge h)
  rw [map_mul,map_pow,hd,one_pow,mul_one,map_mul,map_mul,map_pow] at hr
  have hh := Real.log_nonpos (show 0 ≤ v x * v e ^ C * v b by positivity) hr
  rw [Real.log_mul (by positivity) hb.ne',Real.log_mul hx.ne' (by positivity),Real.log_pow] at hh
  rw [Real.posLog_eq_log (by rw [abs_of_pos hx]; exact (lt_of_not_ge h).le)]
  linarith

theorem pole_fee (S : Finset (FinitePlace K)) (x : K) (C D : ℕ)
    (E A : FinitePlace K → ℝ)
    (hE : Function.HasFiniteSupport E) (hA : Function.HasFiniteSupport A)
    (h : ∀ v ∉ S, ∃ e b d : K, 0 < v e ∧ v e ≤ 1 ∧ 0 < v b ∧ v b ≤ 1 ∧ v d = 1 ∧
        v (x * e ^ C * b * d ^ D) ≤ 1 ∧ E v = -Real.log (v e) ∧ A v = -Real.log (v b)) :
    fee S x ≤ C * away S E + away S A := by
  obtain ⟨T,hT⟩ := IntegralCost.support x
  let U := (S ∪ T) ∪ (hE.toFinset ∪ hA.toFinset)
  have hs : S ⊆ U := Finset.subset_union_left.trans Finset.subset_union_left
  have h' : T ⊆ U := Finset.subset_union_right.trans Finset.subset_union_left
  have he : Function.support E ⊆ U := fun v hv => Finset.mem_union_right _
    (Finset.mem_union_left _ (hE.mem_toFinset.mpr hv))
  have ha : Function.support A ⊆ U := fun v hv => Finset.mem_union_right _
    (Finset.mem_union_right _ (hA.mem_toFinset.mpr hv))
  rw [IntegralCost.cost_on hs (fun v hv => hT v (mt (fun h => h' h) hv)),
    away_sum hs he,away_sum hs ha,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v hv => ?_
  obtain ⟨e,b,d,he,he',hb,hb',hd,hr,hE',hA'⟩ := h v (Finset.mem_sdiff.mp hv).2
  rw [hE',hA']
  exact local_pole v x e b d C D he he' hb hb' hd hr

end RPH.ModelHeight
