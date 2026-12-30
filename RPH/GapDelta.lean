module

public import RPH.GapDefs
public import RPH.SimplePrimeRadPlaces

@[expose] public section


/-! The finite-place correction for the trace polynomial of the gap. -/
noncomputable section
open NumberField Finset RPH.Edge
open scoped Classical
namespace RPH.SimplePrime.Gap
variable {K I : Type} [Field K] [NumberField K] [Fintype I]

def twoMin (r : I → ℝ) : ℝ :=
  let T := (univ : Finset (I × I)).filter (fun p => p.1 ≠ p.2)
  if h : T.Nonempty then T.inf' h (fun p => r p.1 + r p.2) else 0

theorem twoMin_le (r : I → ℝ) {i j : I} (h : i ≠ j) :
    twoMin r ≤ r i + r j := by
  let T := (univ : Finset (I × I)).filter (fun p => p.1 ≠ p.2)
  have hm : (i,j) ∈ T := mem_filter.mpr ⟨mem_univ _,h⟩
  rw [twoMin,dite_eq_left (show T.Nonempty from ⟨_,hm⟩)]
  exact inf'_le _ hm

theorem twoMin_eq (r : I → ℝ) (hd : 1 < Fintype.card I) :
    ∃ i j, i ≠ j ∧ twoMin r = r i + r j := by
  obtain ⟨i,j,h⟩ := Fintype.one_lt_card_iff.mp hd
  let T := (univ : Finset (I × I)).filter (fun p => p.1 ≠ p.2)
  have ht : T.Nonempty := ⟨(i,j),mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨p,hp,he⟩ := exists_mem_eq_inf' ht (fun p => r p.1 + r p.2)
  exact ⟨p.1,p.2,(mem_filter.mp hp).2,by rw [twoMin,dite_eq_left ht]; exact he⟩

theorem twoMin_bound (r : I → ℝ) (hd : 1 < Fintype.card I) :
    Fintype.card I * twoMin r ≤ 2 * ∑ i, r i := by
  have hn : 0 < Fintype.card I := Nat.zero_lt_of_lt hd
  have one (i : I) : ((Fintype.card I : ℝ)-1) * twoMin r ≤
      ((Fintype.card I : ℝ)-1) * r i + ((∑ j, r j) - r i) := by
    have h := sum_le_sum (s := univ.erase i) (fun j hj => twoMin_le r (mem_erase.mp hj).1.symm)
    rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_const,nsmul_eq_mul,
      card_erase_of_mem (mem_univ i),card_univ,Nat.cast_sub hn,Nat.cast_one,
      ← (sum_erase_add univ r (mem_univ i)),add_sub_cancel_right] at *
    exact h
  have H := sum_le_sum (s := univ) fun i _ => one i
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum,sum_sub_distrib,
    sum_const,nsmul_eq_mul,card_univ] at H
  have H' : (1:ℝ) < Fintype.card I := by exact_mod_cast hd
  apply le_of_mul_le_mul_left _ (sub_pos.mpr H')
  linarith

def atDelta (Y : I → K) (v : FinitePlace K) : ℝ :=
  twoMin (fun i => -Real.log (v (Y i)))

def delta (x : K) : ℝ :=
  (∑ᶠ v : FinitePlace K, atDelta (fun i : Roots x => i.val) v) / Module.finrank ℚ K

theorem atDelta_unit (Y : I → K) (v : FinitePlace K) (h : ∀ i, v.val (Y i) = 1) :
    atDelta Y v = 0 := by
  unfold atDelta twoMin
  dsimp only
  split
  · rename_i hn
    obtain ⟨i,_,e⟩ := exists_mem_eq_inf' hn (fun p => -Real.log (v (Y p.1)) + -Real.log (v (Y p.2)))
    rw [e]
    change -Real.log (v.val (Y i.1)) + -Real.log (v.val (Y i.2)) = 0
    rw [h,h,Real.log_one,neg_zero,add_zero]
  · rfl

theorem atDelta_finite (Y : I → K) (hY : ∀ i, Y i ≠ 0) :
    Function.HasFiniteSupport (atDelta Y) := by
  obtain ⟨S,hS⟩ := Moving.units_off_finite hY
  exact S.finite_toSet.subset fun v hv => by_contradiction fun hn => hv (atDelta_unit Y v (hS v hn))

theorem delta_sum (x : K) (S : Finset (FinitePlace K))
    (hS : ∀ v ∉ S, ∀ i : Roots x, v.val i.val = 1) :
    delta x = (∑ v ∈ S, atDelta (fun i : Roots x => i.val) v) / Module.finrank ℚ K := by
  unfold delta
  rw [finsum_eq_sum_of_support_subset _ (s := S)]
  exact fun v hv => by_contradiction fun hn => hv (atDelta_unit _ v (hS v hn))

theorem finite_integral_le {x : K} (hx : IsIntegral ℤ x) (v : FinitePlace K) :
    v.val x ≤ 1 := by
  change v x ≤ 1
  rw [← FinitePlace.norm_embedding_eq v x]
  exact FinitePlace.norm_le_one K v.maximalIdeal (⟨x,hx⟩ : 𝓞 K)

theorem atDelta_le (Y : I → K) (hY : ∀ i, Y i ≠ 0) (hd : 1 < Fintype.card I)
    (v : FinitePlace K) :
    Fintype.card I * atDelta Y v ≤ 2 * -Real.log (v.val (∏ i, Y i)) := by
  rw [map_prod,Real.log_prod (fun i _ => (v.val.pos (hY i)).ne'),← sum_neg_distrib]
  exact twoMin_bound _ hd

variable [IsGalois ℚ K]

theorem root_ne {x : K} (hx : x ≠ 0) (i : Roots x) : i.val ≠ 0 := by
  obtain ⟨σ,hσ⟩ := conjugate x i
  rw [hσ]
  exact (map_ne_zero_iff σ σ.injective).mpr hx

theorem root_int {x : K} (hx : IsIntegral ℤ x) (i : Roots x) : IsIntegral ℤ i.val := by
  obtain ⟨σ,hσ⟩ := conjugate x i
  rw [hσ]
  exact hx.map σ

theorem delta_finite {x : K} (hx : x ≠ 0) :
    Function.HasFiniteSupport (atDelta (fun i : Roots x => i.val)) :=
  atDelta_finite _ (root_ne hx)

theorem delta_nonneg {x : K} (hx : x ≠ 0) (hint : IsIntegral ℤ x)
    (hd : 1 < Fintype.card (Roots x)) : 0 ≤ delta x := by
  obtain ⟨S,hS⟩ := Moving.units_off_finite (x := fun i : Roots x => i.val) (root_ne hx)
  rw [delta_sum _ S hS]
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro v _
  have hb (i : Roots x) : 0 ≤ -Real.log (v i.val) :=
    neg_nonneg.mpr (Real.log_nonpos (v.val.nonneg _) (finite_integral_le (root_int hint i) v))
  unfold atDelta
  obtain ⟨i,j,_,e⟩ := twoMin_eq (fun i : Roots x => -Real.log (v i.val)) hd
  rw [e]
  exact add_nonneg (hb i) (hb j)

theorem delta_bound {x : K} (s : K →ₐ[ℚ] ℂ) (hx : x ≠ 0) (hint : IsIntegral ℤ x)
    (hd : 1 < Fintype.card (Roots x)) :
    (Fintype.card (Roots x) : ℝ) * delta x ≤
      2 * Real.log ‖s (∏ i : Roots x, i.val)‖ := by
  let Y := fun i : Roots x => i.val
  let : Fact (((minpoly ℚ x).map (algebraMap ℚ K)).Splits) := ⟨Normal.splits inferInstance _⟩
  obtain ⟨z,hz⟩ := Rank.integral_product (minpoly.irreducible (Algebra.IsIntegral.isIntegral x))
    (β := principal x) hint
  have hz' : z ≠ 0 := by
    intro h
    apply (prod_ne_zero_iff.mpr (show ∀ i ∈ univ, Y i ≠ 0 from fun i _ => root_ne hx i))
    rw [show ∏ i, Y i = (z : K) from hz.symm,h,Int.cast_zero]
  have habs (v : FinitePlace K) : v (z.natAbs : K) = v.val (∏ i, Y i) := by
    change v.val (z.natAbs : K) = v.val _
    rw [show ∏ i, Y i = (z : K) from hz.symm,← Int.cast_natCast,Int.natCast_natAbs]
    rcases le_total 0 z with e|e
    · rw [abs_of_nonneg e]
    · rw [abs_of_nonpos e,Int.cast_neg,map_neg_eq_map]
  obtain ⟨S,hS⟩ := Moving.units_off_finite (x := Y) (root_ne hx)
  have hN : (∑ v ∈ S, -Real.log (v.val (∏ i, Y i))) =
      (Module.finrank ℚ K : ℝ) * Real.log ‖s (∏ i, Y i)‖ := by
    have hh := sum_neg_log_nat K z.natAbs (Int.natAbs_ne_zero.mpr hz')
    rw [finsum_eq_sum_of_support_subset _ (s := S)] at hh
    · simp only [habs] at hh
      have he : ‖s (∏ i, Y i)‖ = (z.natAbs:ℝ) := by
        rw [show ∏ i, Y i = (z : K) from hz.symm,map_intCast]
        simp
      rw [he]
      exact hh
    intro v hv
    by_contra hn
    exact hv (by dsimp only; rw [habs,map_prod,prod_eq_one (fun i _ => hS v hn i),Real.log_one,neg_zero])
  have h := sum_le_sum (s := S) (fun v _ => atDelta_le Y (root_ne hx) hd v)
  rw [← mul_sum,← mul_sum,hN] at h
  rw [delta_sum _ S hS,← mul_div_assoc]
  apply (div_le_iff₀ (by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K))).mpr
  exact h.trans_eq (by unfold Y; ring)

end RPH.SimplePrime.Gap
