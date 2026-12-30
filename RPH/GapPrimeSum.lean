module

public import RPH.GapGaloisPlace
public import RPH.SimplePrimeTotal

@[expose] public section


/-! Collect the finite-place correction prime by prime. -/
noncomputable section
open NumberField Finset
open scoped Classical
namespace RPH.SimplePrime.Gap

variable {K : Type} [Field K] [NumberField K] {p q : ℕ} {v : FinitePlace K}

theorem above_one : v ∈ above K {p} ↔ p.Prime ∧ v (p : K) ≠ 1 := by
  simp [mem_above]

theorem above_disjoint (h : p ≠ q) : Disjoint (above K {p}) (above K {q}) := by
  refine disjoint_left.mpr ?_
  intro v hv hw
  obtain ⟨hp,hv⟩ := above_one.mp hv
  obtain ⟨hq,hw⟩ := above_one.mp hw
  exact hw (unit_at_other v ((Nat.coprime_primes hp hq).mpr h) hv)

theorem above_log (K : Type) [Field K] [NumberField K] (hp : p.Prime) :
    (∑ v ∈ above K {p}, -Real.log (v (p : K))) = (Module.finrank ℚ K : ℝ) * Real.log p := by
  rw [← sum_neg_log_nat K p hp.ne_zero]
  symm
  apply finsum_eq_sum_of_support_subset
  intro v hv
  exact above_one.mpr ⟨hp,fun h => hv (by dsimp only; rw [h,Real.log_one,neg_zero])⟩

theorem place_above (K : Type) [Field K] [NumberField K] (hp : p.Prime) :
    ∃ v : FinitePlace K, v (p : K) ≠ 1 := by
  by_contra! h
  have he : above K {p} = ∅ := by
    ext v
    simp [above_one,h]
  have pos : 0 < (Module.finrank ℚ K : ℝ) * Real.log p :=
    mul_pos (by exact_mod_cast Module.finrank_pos) (Real.log_pos (by exact_mod_cast hp.one_lt))
  rw [← above_log K hp,he,sum_empty] at pos
  exact lt_irrefl _ pos

def primeTerm (x : K) (p : ℕ) : ℝ :=
  if h : p.Prime then minP x (place_above K h).choose p * Real.log p else 0

variable [IsGalois ℚ K] {x : K} (hi : IsIntegral ℤ x) (hd : 1 < Fintype.card (Roots x))

include hi hd in
theorem primeTerm_eq (hp : p.Prime) (hv : v (p : K) ≠ 1) :
    primeTerm x p = minP x v p * Real.log p := by
  rw [primeTerm,dite_eq_left hp,minP_independent hp (place_above K hp).choose_spec hv hi hd]

include hi hd in
theorem prime_sum (p : ℕ) :
    (∑ v ∈ above K {p}, atDelta (fun i : Roots x => i.val) v) =
      Module.finrank ℚ K * primeTerm x p := by
  by_cases hp : p.Prime
  · let w := (place_above K hp).choose
    have hw : w (p : K) ≠ 1 := (place_above K hp).choose_spec
    rw [primeTerm_eq hi hd hp hw,mul_left_comm,← above_log K hp,mul_sum]
    apply sum_congr rfl
    intro v hv
    have hv' := (above_one.mp hv).2
    rw [atDelta_eq hp hv' hd,minP_independent hp hv' hw hi hd]
  · have he : above K {p} = ∅ := by ext v; simp [above_one,hp]
    rw [he,sum_empty,primeTerm,dite_eq_right hp,mul_zero]

include hi hd in
theorem prime_support (hx : x ≠ 0) : Function.HasFiniteSupport (primeTerm x) := by
  let U := (delta_finite hx).toFinset
  obtain ⟨T,hT⟩ := above_superset U
  apply T.finite_toSet.subset
  intro p hp
  by_contra hn
  have hsum : (∑ v ∈ above K {p}, atDelta (fun i : Roots x => i.val) v) = 0 := by
    apply sum_eq_zero
    intro v hv
    by_contra he
    have hu : v ∈ U := (delta_finite hx).mem_toFinset.mpr he
    obtain ⟨q,hq,hq',hv'⟩ := mem_above.mp (hT hu)
    exact disjoint_left.mp (above_disjoint (show p ≠ q from fun e => hn (e.symm ▸ hq)))
      hv (above_one.mpr ⟨hq',hv'⟩)
  rw [prime_sum hi hd] at hsum
  exact hp ((mul_eq_zero.mp hsum).resolve_left
    (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := K)).ne'))

include hi hd in
theorem delta_primes (hx : x ≠ 0) : delta x = ∑ᶠ p : ℕ, primeTerm x p := by
  let U := (delta_finite hx).toFinset
  obtain ⟨T,hT⟩ := above_superset U
  let S := T ∪ (prime_support hi hd hx).toFinset
  let V := fun p : ℕ => above K {p}
  have hsub : Function.support (atDelta (fun i : Roots x => i.val)) ⊆ ↑(S.biUnion V) := by
    intro v hv
    obtain ⟨p,hp,hp',hv'⟩ := mem_above.mp (hT ((delta_finite hx).mem_toFinset.mpr hv))
    exact mem_biUnion.mpr ⟨p,mem_union_left _ hp,above_one.mpr ⟨hp',hv'⟩⟩
  have hs : Function.support (primeTerm x) ⊆ ↑S := fun p hp =>
    mem_union_right _ ((prime_support hi hd hx).mem_toFinset.mpr hp)
  have hv : (↑S : Set ℕ).PairwiseDisjoint V := fun _ _ _ _ hpq => above_disjoint hpq
  rw [delta,finsum_eq_sum_of_support_subset _ hsub,finsum_eq_sum_of_support_subset _ hs,
    sum_biUnion hv]
  simp only [V,prime_sum hi hd,← mul_sum]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := K)).ne')

end RPH.SimplePrime.Gap
