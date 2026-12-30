module

public import RPH.GapProjection

@[expose] public section


/-! Distinguishing two-character terms using a place at which one factor expands. -/
noncomputable section
open Polynomial RPH.Edge Finset
open scoped Classical
namespace RPH.SimplePrime.Gap

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {x : K} {β : ℝ}

theorem root_ne_zero (s : K →ₐ[ℚ] ℂ) (he : s x = (β : ℂ)) (hx : 1 < β)
    (i : Roots x) : i.val ≠ 0 := by
  obtain ⟨σ,hσ⟩ := conjugate x i
  rw [hσ,map_ne_zero_iff _ σ.injective]
  intro h
  have h' := lift_norm he hx
  rw [h,map_zero,norm_zero] at h'
  exact (not_lt_of_ge zero_le_one) h'

theorem pisot_pair (s : K →ₐ[ℚ] ℂ) (he : s x = (β : ℂ)) (hr : 2 < Main.threshold_rank β)
    (hp : Main.Pisot β) (j : Roots x) (hj : j ≠ principal x) :
    1 < ‖s x‖ * ‖s j.val‖ := by
  let : Fact (((minpoly ℚ x).map (algebraMap ℚ K)).Splits) := ⟨Normal.splits inferInstance _⟩
  have hd : 2 < (univ : Finset (Roots x)).card := by
    rw [card_univ,Edge.card_roots,lift_minpoly he]
    dsimp only [Main.threshold_rank] at hr
    split_ifs at hr <;> omega
  have hi := (lift_integral he).mpr hp.2.1
  obtain ⟨m,hm⟩ := Rank.integral_product (minpoly.irreducible
    (Algebra.IsIntegral.isIntegral (R := ℚ) x)) (β := principal x) hi
  have hm' : m ≠ 0 := by
    intro h
    rw [h,Int.cast_zero] at hm
    exact (prod_ne_zero_iff.mpr fun i _ => root_ne_zero s he hp.1 i) hm.symm
  let N := fun i : Roots x => ‖s i.val‖
  have hn : 1 ≤ ∏ i, N i := by
    dsimp only [N]
    rw [← norm_prod,← map_prod,← hm,map_intCast,Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hm'
  let T := (univ.erase (principal x)).erase j
  have hj' : j ∈ univ.erase (principal x) := mem_erase.mpr ⟨hj,mem_univ _⟩
  have hT : T.Nonempty := by
    apply card_pos.mp
    unfold T
    rw [card_erase_of_mem hj',card_erase_of_mem (mem_univ _)]
    omega
  have hs (i : Roots x) (hi : i ∈ T) : N i < 1 :=
    pisot_small s he hp i (mem_erase.mp (mem_erase.mp hi).2).1
  have ht : (∏ i ∈ T, N i) < 1 := by
    have hn' (i : Roots x) (_ : i ∈ T) : 0 < N i :=
      norm_pos_iff.mpr ((map_ne_zero_iff _ s.injective).mpr (root_ne_zero s he hp.1 i))
    obtain ⟨i,hi⟩ := hT
    simpa only [prod_const_one] using prod_lt_prod₀ (g := fun _ => (1 : ℝ))
      hn' (fun i h => (hs i h).le) ⟨i,hi,hs i hi⟩
  rw [← mul_prod_erase _ N (mem_univ (principal x)),← mul_prod_erase _ N hj',← mul_assoc] at hn
  exact hn.trans_lt (mul_lt_of_lt_one_right
    (mul_pos (lt_trans zero_lt_one (lift_norm he hp.1))
      (norm_pos_iff.mpr ((map_ne_zero_iff _ s.injective).mpr (root_ne_zero s he hp.1 j)))) ht)

theorem expanding_pair (s : K →ₐ[ℚ] ℂ) (he : s x = (β : ℂ)) (ht : Main.Pisot β ∨ Main.Salem β)
    (hr : 2 < Main.threshold_rank β) (j : Roots x) (hj : j ≠ principal x)
    (hne : x * j.val ≠ 1) : 1 < ‖s x‖ * ‖s j.val‖ := by
  rcases ht with hp | hs
  · exact pisot_pair s he hr hp j hj
  let : Fact (((minpoly ℚ x).map (algebraMap ℚ K)).Splits) := ⟨Normal.splits inferInstance _⟩
  have hx := lift_norm he hs.1
  obtain ⟨σ,hσ⟩ := ((Main.types he hs.1).2.mp hs).2.2
  let γ : Roots x := ⟨_,rootSet_mapsTo σ.toAlgHom (principal x).property⟩
  have h' : j.val ≠ (principal x).val⁻¹ := by
    intro h
    apply hne
    rw [h]
    exact mul_inv_cancel₀ (root_ne_zero s he hs.1 (principal x))
  rw [Rank.salem_unit_norm (minpoly.irreducible (Algebra.IsIntegral.isIntegral _)) s
    (principal x) hx (root_bound (small s he (.inr hs))) γ hσ j hj h',mul_one]
  exact hx

variable {k : ℕ} {a : ℕ → Fin k → ℝ} (f : LocalFrame a K)
  (he : f.incl x = (β : ℂ))

include he in
theorem pair_ne_one (hr : 2 < Main.threshold_rank β) (hp : Main.Pisot β)
    (i j : Roots x) (hij : i ≠ j) : i.val * j.val ≠ 1 := by
  let : Fact (((minpoly ℚ x).map (algebraMap ℚ K)).Splits) := ⟨Normal.splits inferInstance _⟩
  obtain ⟨σ,e,he',h⟩ := Rank.send_root (minpoly.irreducible
    (Algebra.IsIntegral.isIntegral _)) i (principal x)
  have hj : e j ≠ principal x := he' ▸ e.injective.ne hij.symm
  have hm := pisot_pair f.incl he hr hp (e j) hj
  intro heq
  have hmul : σ (i.val * j.val) = x * (e j).val := by rw [map_mul,← h,← h,he']; rfl
  rw [← norm_mul,← map_mul,← hmul,heq,map_one,map_one,norm_one] at hm
  exact lt_irrefl _ hm

end RPH.SimplePrime.Gap
