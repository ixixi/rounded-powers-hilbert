module

public import RPH.LocalFrame

@[expose] public section


/-! Restricting the centres to one progression. The resulting local
frame has period one and the same torus. -/
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
namespace RPH
variable {k d : ℕ} {K : Type} [Field K] [NumberField K]

namespace LocalFrame
variable {a : ℕ → Fin k → ℝ} (f : LocalFrame a K)

def residue (c : ℕ) : LocalFrame (fun n => a (f.M*n+c)) K where
  galois := f.galois
  incl := f.incl
  M := 1
  pos := Nat.one_pos
  s := f.s
  g := f.g
  free := f.free
  support := f.support
  seed := fun r x => x ^ r • f.seed c x
  covers := by
    intro r x hx σ
    exact f.covers _ _ (show f.seed c x ≠ 0 from fun he => hx (by rw [he,smul_zero])) σ
  lift := by
    intro r n i
    rw [one_mul]
    simp only [Pi.smul_apply,smul_eq_mul,← mul_assoc,← pow_add]
    exact f.lift c (n+r) i

theorem residue_coeff (c : ℕ) (v : Place K) (x : K) :
    (f.residue c).coeff 0 v x = f.coeff c v x := by
  cases v <;> simp [coeff,residue]

theorem residue_W (c : ℕ) : (f.residue c).W 0 = f.W c := by
  simp only [W,residue_coeff]
  rfl

theorem residue_projected (c : ℕ) (π : (Fin k → K) →ₗ[K] (Fin d → K))
    (u : Fin f.s → ℤ) :
    (f.residue c).projected π 0 u = f.projected π c u := by
  unfold projected
  simp only [residue_coeff]
  rfl

theorem residue_pullback (c : ℕ) (π : (Fin k → K) →ₗ[K] (Fin d → K)) :
    (f.residue c).pullback π 0 = f.pullback π c := by
  funext N i
  unfold pullback
  rw [show (f.residue c).projected π 0 = f.projected π c from funext (f.residue_projected c π)]
  rfl

theorem residue_good_iff (c : ℕ) : (f.residue c).Good ↔ f.GoodAt c := by
  have h : (f.residue c).GoodAt 0 ↔ f.GoodAt c := by
    simp only [GoodAt,residue_W,residue_pullback]
    rfl
  refine ⟨fun hg => h.mp (hg 0 Nat.one_pos),fun hg r hr => ?_⟩
  change r < 1 at hr
  rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hr)]
  exact h.mpr hg

theorem coeff_add (c t : ℕ) (v : Place K) (x : K) :
    f.coeff (f.M*t+c) v x = x^t • f.coeff c v x := by
  cases v with
  | inr _ => simp [coeff]
  | inl σ =>
    funext i
    let b (u : Fin f.s → ℤ) := f.coeff (f.M*t+c) (.inl σ) (f.value u) i -
      f.value u ^ t * f.coeff c (.inl σ) (f.value u) i
    have hz (n : ℕ) : ∑ u ∈ f.support, f.value u ^ n * b u = 0 := by
      have hd := congrFun (f.chart_sum σ (f.M*t+c) n) i
      have he := congrFun (f.chart_sum σ c (n+t)) i
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,pow_add,Nat.mul_add,
        Nat.add_assoc] at hd he
      simp only [b,mul_sub,← mul_assoc,Finset.sum_sub_distrib,hd,he,sub_self]
    by_cases h' : ∃ u ∈ f.support, f.value u = x
    · obtain ⟨u,hu,rfl⟩ := h'
      exact sub_eq_zero.mp (power_unique f.value_injective f.support b hz _ hu)
    have h₀ (r : ℕ) : f.coeff r (.inl σ) x = 0 :=
      not_ne_iff.mp (fun h => h' (f.support_of_chart h))
    rw [h₀,h₀,smul_zero]

theorem W_add (c t : ℕ) : f.W (f.M*t+c) = f.W c := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,v,w,hv,hw,rfl⟩
    rw [coeff_add,coeff_add,← smul_sub]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x,v,w,hv,hw,rfl⟩)
  apply Submodule.span_le.mpr
  rintro _ ⟨x,v,w,hv,hw,rfl⟩
  by_cases h : x = 0
  · subst x
    cases v <;> simp [grows] at hv
    norm_num at hv
  rw [SetLike.mem_coe,← Submodule.smul_mem_iff _ (pow_ne_zero t h),smul_sub,← coeff_add,← coeff_add]
  exact Submodule.subset_span ⟨x,v,w,hv,hw,rfl⟩

theorem projected_add (π : (Fin k → K) →ₗ[K] (Fin d → K)) (c t : ℕ) (u : Fin f.s → ℤ) :
    f.projected π (f.M*t+c) u = f.value u ^ t • f.projected π c u := by
  unfold projected
  split
  · rw [coeff_add,map_smul]
  rw [smul_zero]

end LocalFrame
end RPH
