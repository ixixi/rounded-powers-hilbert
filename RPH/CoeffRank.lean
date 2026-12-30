module

public import RPH.CoeffRows

@[expose] public section


/-! Dimension of the rational row space of a local projection. -/
noncomputable section
open scoped Classical
open Finset Module
namespace RPH.Coeff
variable {k J c h d : ℕ} {X : ℝ} {A : Fin J → Fin k → ℝ}
  {K : Type} [Field K] [NumberField K]
  {π : (Fin k → K) →ₗ[K] (Fin d → K)}

def combine (r : Fin d → Fin k → ℚ) : (Fin d → ℚ) →ₗ[ℚ] (Fin k → ℚ) where
  toFun z := ∑ j, z j • r j
  map_add' := by intros; simp [add_smul,sum_add_distrib]
  map_smul' := by intros; simp [smul_sum,mul_smul]

theorem combine_apply {r : Fin d → Fin k → ℚ} (hr : ∀ v j, π v j = row K (r j) v)
    (l : Fin d → ℚ) (x : Fin k → K) :
    row K (combine r l) x = row K l (π x) := by
  simp only [row_apply, hr, combine,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,Rat.cast_sum,Rat.cast_mul,sum_mul,mul_sum]
  rw [sum_comm]
  simp [mul_assoc]

theorem combine_injective (ho : Function.Surjective π) {r : Fin d → Fin k → ℚ}
    (hr : ∀ v j, π v j = row K (r j) v) : Function.Injective (combine r) := by
  intro l m he
  funext j
  obtain ⟨v,hv⟩ := ho (Pi.single j 1)
  have h := congrArg (fun z => row K z v) he
  rw [combine_apply hr,combine_apply hr,hv,row_single,row_single] at h
  exact_mod_cast h

theorem combine_range {e : Fin d → Fin k} (hn : ∀ j, π (Pi.single (e j) 1) = Pi.single j 1)
    {r : Fin d → Fin k → ℚ} (hr : ∀ v j, π v j = row K (r j) v) (l : Fin k → ℚ) :
    l ∈ LinearMap.range (combine r) ↔ LinearMap.ker π ≤ LinearMap.ker (row K l) := by
  constructor
  · rintro ⟨z,rfl⟩ v hv
    rw [LinearMap.mem_ker,combine_apply hr,LinearMap.mem_ker.mp hv,map_zero]
  · intro H
    refine ⟨l ∘ e,?_⟩
    have he (v : Fin k → K) : row K l v = row K (l ∘ e) (π v) := by
      let z := ∑ j, π v j • (Pi.single (e j) 1 : Fin k → K)
      have hv : v-z ∈ LinearMap.ker π := by
        rw [LinearMap.mem_ker,map_sub,Projection.normalized_surjective hn,sub_self]
      have ht := LinearMap.mem_ker.mp (H hv)
      rw [map_sub,sub_eq_zero] at ht
      rw [ht]
      unfold z
      simp only [map_sum,map_smul,row_single,smul_eq_mul]
      rw [row_apply]
      exact sum_congr rfl fun j _ => mul_comm _ _
    funext i
    have h := he (Pi.single i 1)
    rw [← combine_apply hr,row_single,row_single] at h
    exact_mod_cast h.symm

theorem quotient_dimension {W : Submodule K (Fin k → K)} {L : Submodule ℚ (Fin k → ℚ)}
    (hw : ∀ (σ : K ≃ₐ[ℚ] K) (x : Fin k → K), x ∈ W → σ ∘ x ∈ W)
    [IsGalois ℚ K] (he : ∀ l, W ≤ LinearMap.ker (row K l) ↔ l ∈ L) :
    finrank ℚ L + finrank K W = k := by
  obtain ⟨d,π,e,_,hk,hn⟩ := Projection.quotient_columns W
  have ho : Function.Surjective π := fun x => ⟨_,Projection.normalized_surjective hn x⟩
  obtain ⟨r,hr⟩ := rational_rows (Projection.normalized_rational hw hk hn)
  have hl : LinearMap.range (combine r) = L := by
    ext l
    rw [combine_range hn hr,hk,he]
  have H := π.finrank_range_add_finrank_ker
  rw [← hl,LinearMap.finrank_range_of_inj (combine_injective ho hr),finrank_pi,
    Fintype.card_fin]
  rw [LinearMap.range_eq_top.mpr ho,hk] at H
  simpa using H

namespace Data
variable (D : Data X A K)

theorem dimension (hi : IsIntegral ℤ D.x) (hh : h = Rank.collapse D.f.incl D.x)
    (hp : 0 < h) (c : ℕ) (ho : Function.Surjective π)
    (hk : LinearMap.ker π = D.frame.W c) :
    d = finrank ℚ (space X A h c) := by
  let := D.f.galois
  have H := π.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ho,hk] at H
  have hd : d + finrank K (D.frame.W c) = k := by simpa using H
  exact Nat.add_right_cancel (hd.trans (quotient_dimension (D.frame.stable c)
    (fun l => D.finite_iff hi hh hp l c)).symm)

theorem rank_eq (hi : IsIntegral ℤ D.x) (hh : h = Rank.collapse D.f.incl D.x)
    (hp : 0 < h) : D.frame.s = conjugateRank D.f.incl (D.x^h) := by
  subst h
  exact D.f.rank_link D.large (Nat.succ_pos _) D.base hi hp (D.multiple rfl hp)

theorem rank_pos : 0 < D.frame.s :=
  D.f.rank_pos (Nat.succ_pos _) fun _ => one_lt_pow₀ D.large (Nat.succ_ne_zero _)

theorem necessary_dimension (hi : IsIntegral ℤ D.x) (hh : h = Rank.collapse D.f.incl D.x)
    (hp : 0 < h) (c : ℕ) (hg : D.frame.GoodAt c) :
    finrank ℚ (space X A h c) < conjugateRank D.f.incl (D.x^h) := by
  obtain ⟨d,m,_,_,⟨Q⟩⟩ := LocalProjection.frame_coordinates D.frame c
  rw [← D.rank_eq hi hh hp,← D.dimension hi hh hp c Q.onto Q.kernel]
  apply lt_of_not_ge
  intro hle
  apply invariant_obstruction (D.frame.pullback Q.π c 2) D.rank_pos hle _
    (hg d Q.π Q.onto Q.rational Q.kernel 2 (by decide))
  intro i
  simp only [LocalFrame.pullback, map_sum, map_mul, AlgEquiv.commutes, map_prod,
    map_zpow₀, map_pow, negative_variable, neg_sq]

theorem coeff_zero {l : Fin k → ℚ} (hz : ∀ j, row K l (D.coefficient c j) = 0)
    (v : Place K) (z : K) : row K l (D.frame.coeff c v z) = 0 := by
  cases v with
  | inr p => exact map_zero _
  | inl σ =>
    change row K l (σ.symm ∘ D.seed c (σ z)) = 0
    rw [row_commutes,seed,map_sum]
    simp [apply_ite (row K l),hz]

theorem needs_independence (c : ℕ) (hg : D.frame.GoodAt c) : independent A := by
  let := D.f.galois
  obtain ⟨d,π,e,_,hk,hn⟩ := Projection.quotient_columns (D.frame.W c)
  have ho : Function.Surjective π := fun x => ⟨_,Projection.normalized_surjective hn x⟩
  have hp := Projection.normalized_rational (D.frame.stable c) hk hn
  obtain ⟨r,hr⟩ := rational_rows hp
  rw [D.independent_iff c]
  intro l hl i
  have hW : D.frame.W c ≤ LinearMap.ker (row K l) := by
    rw [D.annihilates_iff]
    intro j v _
    rw [D.coeff_zero hl,hl]
  obtain ⟨z,hz⟩ := (combine_range hn hr l).mpr (hk.symm ▸ hW)
  have hzero (u) : row K z (D.frame.projected π c u) = 0 := by
    rw [LocalFrame.projected]
    split
    · rw [← combine_apply hr,hz,D.coeff_zero hl]
    · exact map_zero _
  have hli := (hg d π ho hp hk 1 (by decide)).1.linearIndependent
  let F := Functions D.frame.s ℂ
  let ρ := (algebraMap ℂ F).comp D.frame.incl.toRingHom
  have hh : ∑ j, D.frame.incl (z j : K) • D.frame.pullback π c 1 j = 0 := by
    simp only [LocalFrame.pullback,Algebra.smul_def,Finset.mul_sum,← mul_assoc]
    rw [sum_comm]
    apply sum_eq_zero
    intro u _
    rw [← sum_mul]
    apply mul_eq_zero_of_left
    have ht := congrArg ρ (hzero u)
    simpa only [ρ,row_apply,map_sum,map_mul,map_zero,RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe] using! ht
  have ht : z = 0 := by
    funext j
    have h := Fintype.linearIndependent_iff.mp hli _ hh j
    simpa using h
  rw [← hz,ht,map_zero]
  rfl

end Data
end RPH.Coeff
