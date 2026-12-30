module

public import RPH.JointRealSplit

@[expose] public section


/-! Disjoint sign-changing intervals and stability under coefficient perturbations. -/
noncomputable section
open Polynomial RPH.Groups Filter Topology
namespace RPH.Joint

variable {d : ℕ}

/-- The intervals need not be in the order in which the roots were supplied. -/
theorem real_radius (r : Fin d → ℝ) (hr : Function.Injective r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j, i ≠ j → 2*δ < |r i - r j| := by
  have h : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → 2*δ < |r i - r j| := by
    refine eventually_all.mpr (fun i => eventually_all.mpr fun j => ?_)
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have hp := abs_pos.mpr (sub_ne_zero.mpr (hr.ne hij))
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (half_pos hp))] with δ hδ
    intro _
    change δ < |r i - r j| / 2 at hδ
    linarith
  exact ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and h).exists

theorem real_sign (r : Fin d → ℝ) {δ : ℝ} (hp : 0 < δ)
    (hgap : ∀ i j, i ≠ j → 2*δ < |r i - r j|) (i : Fin d) :
    (∏ j, (r i - δ - r j)) * (∏ j, (r i + δ - r j)) < 0 := by
  rw [← Finset.prod_mul_distrib,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  apply mul_neg_of_neg_of_pos
  · exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
  · apply Finset.prod_pos
    intro j hj
    have hh : δ < |r i - r j| := by
      have := hgap i j (Finset.mem_erase.mp hj).1.symm
      linarith
    have h := mul_self_lt_mul_self hp.le hh
    rw [abs_mul_abs_self] at h
    nlinarith

theorem real_interval (p : ℝ[X]) {u v : ℝ} (h : u ≤ v) (hs : p.eval u * p.eval v < 0) :
    ∃ x ∈ Set.Icc u v, p.eval x = 0 := by
  rcases mul_neg_iff.mp hs with h₁ | h₂
  · exact intermediate_value_Icc' h p.continuous.continuousOn ⟨h₁.2.le,h₁.1.le⟩
  · exact intermediate_value_Icc h p.continuous.continuousOn ⟨h₂.1.le,h₂.2.le⟩

/-- All coefficient vectors in a single neighborhood work at once. -/
theorem real_stability (c : Fin d → ℤ) (hc : DistinctRealRoots c) :
    ∀ᶠ v : Fin d → ℝ in 𝓝 (fun i => (c i:ℝ)),
      ∃ t : Fin d → ℝ, Function.Injective t ∧ ∀ i, (monicFamily v).eval (t i) = 0 := by
  obtain ⟨r,hi,hr⟩ := hc
  obtain ⟨δ,hδ,hgap⟩ := real_radius r hi
  have he := real_factorization c r hi hr
  simp only [rationalFamily,monic_map,map_intCast] at he
  have hcont (x : ℝ) : Continuous fun v : Fin d → ℝ => (monicFamily v).eval x := by
    simp only [monicFamily,eval_add,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
    exact continuous_const.add (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).mul continuous_const)
  have sign (i : Fin d) : ∀ᶠ v : Fin d → ℝ in 𝓝 (fun j => (c j:ℝ)),
      (monicFamily v).eval (r i - δ) * (monicFamily v).eval (r i + δ) < 0 := by
    refine ((hcont (r i - δ)).mul (hcont (r i + δ))).continuousAt.eventually (gt_mem_nhds ?_)
    simp only [Pi.mul_apply,he,eval_prod,eval_sub,eval_X,eval_C]
    exact real_sign r hδ hgap i
  filter_upwards [eventually_all.mpr sign] with v hv
  choose t ht hz using fun i => real_interval _ (by linarith) (hv i)
  refine ⟨t,fun i j hij => ?_,hz⟩
  by_contra hn
  apply (hgap i j hn).not_ge
  obtain ⟨hi₁,hi₂⟩ := ht i
  obtain ⟨hj₁,hj₂⟩ := ht j
  rw [abs_le]
  constructor <;> linarith

end RPH.Joint
