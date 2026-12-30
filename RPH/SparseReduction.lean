module

public import RPH.SparseCoordinates
public import RPH.RealThreshold

@[expose] public section


/-! Sparse thresholds and the arithmetic of each residue at finite rank. -/
noncomputable section
open scoped Classical
open Finset Polynomial
namespace RPH.Sparse
variable {k h c : ℕ} {K : Type} [Field K] [NumberField K]
  {X : ℝ} {D : Fin k → ℕ}

theorem positive (hX : 1 < X) (hD : ∀ i, 0 < D i) (i) : 1 < powerTuple X D i :=
  one_lt_pow₀ hX (hD i).ne'

theorem algebraic (ha : IsAlgebraic ℚ X) (D : Fin k → ℕ) (i) :
    IsAlgebraic ℚ (powerTuple X D i) := ha.pow _

theorem frame (hX : 1 < X) (ha : IsAlgebraic ℚ X) (D : Fin k → ℕ) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (f : Frame (powerTuple X D) L)
      (x : L), f.incl x = X ∧
      (0 < Rank.collapse f.incl x → 2 * Rank.collapse f.incl x ∣ f.M) := by
  obtain ⟨L,_,_,_,s,b,hb⟩ := Frame.field_of_algebraic (fun _ : Fin 1 => X) (fun _ => ha)
  let x := b 0
  have he : s x = X := hb 0
  have hn : x ≠ 0 := by
    intro h
    rw [h,map_zero] at he
    have hh : (0 : ℝ) = X := by exact_mod_cast he
    exact (zero_lt_one.trans hX).ne hh
  let m := 2 * max 1 (Rank.collapse s x)
  have hm : 0 < m := Nat.mul_pos (by decide) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  obtain ⟨f,hf,_,hd⟩ := Frame.exists_with_lift s (powerTuple X D) (fun i => x ^ D i)
    (by simp [he,powerTuple]) (fun _ => pow_ne_zero _ hn) hm
  refine ⟨L,inferInstance,inferInstance,f,x,hf.symm ▸ he,?_⟩
  rw [hf]
  intro hp
  exact (show 2 * Rank.collapse s x = m from by unfold m; rw [max_eq_right hp]) ▸ hd

theorem rows_zero (D : Fin k → ℕ) (h : ℕ) : Fintype.card (survivingRows D h 0) = k := by
  simp [survivingRows]

theorem rows_mod (D : Fin k → ℕ) (h c : ℕ) :
    Fintype.card (survivingRows D h (c % h)) = Fintype.card (survivingRows D h c) := by
  have H (i : Fin k) : h ∣ D i * (c % h) ↔ h ∣ D i * c := by
    rw [← Nat.dvd_add_right (show h ∣ D i * (h * (c / h)) from
      dvd_mul_of_dvd_right (dvd_mul_right _ _) _), ← mul_add, Nat.div_add_mod]
  simp only [survivingRows,H]

variable (HP : PairRegular) (HT : ProductRegular) (f : Frame (powerTuple X D) K)
include HP HT

theorem goodAt_iff (hX : 1 < X) (hk : 0 < k) (hD : ∀ i, 0 < D i)
    (hi : Function.Injective D) {x : K} (he : f.incl x = X)
    (hint : IsIntegral ℤ x) (hh : h = Rank.collapse f.incl x)
    (hM : h ∣ f.M) (c : ℕ) :
    f.GoodAt c ↔ Fintype.card (survivingRows D h c) < conjugateRank f.incl (x^h) := by
  let := f.galois
  have hx : 1 < ‖f.incl x‖ := by
    rw [he, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact hX
  have hn : x ≠ 0 := by intro h₀; simp [h₀] at hx; linarith
  have hb (i) : f.b i = x ^ D i := f.incl.injective (by simp [f.lift,he,powerTuple])
  have hp : 0 < h := Nat.pos_of_dvd_of_pos hM f.pos
  have hh' := (least_exceptional f.incl hn hint (hh ▸ hp)).1.2.2
  rw [← hh] at hh'
  obtain ⟨hs,hker,w,hw,hformula⟩ := survivors f hx hint hk hD hi hb hh hM c
  rw [← hs]
  let e := indices D h c
  have hsurj : Function.Surjective (selectRows (K := K) e) :=
    (indices_injective D h c).surjective_comp_right
  constructor
  · intro h
    exact lt_of_not_ge fun hle => f.square_failure _ c (f.rank_pos hk (positive hX hD)) hle
      (h _ _ hsurj (selectRational e) hker 2 (by decide))
  · intro hlt d π hπ _ hker' N hN
    apply ProjectionChange.regular f _ π hsurj hπ (hker.trans hker'.symm)
    rw [hformula]
    obtain ⟨hpos,hinj⟩ := exponents hD hi e (indices_injective D h c) hN
    apply standard_regular HP HT f.incl _ (hint.pow h) hh' hs w hw _ hpos hinj hlt
    · intro j i
      have hp' : Irreducible (minpoly ℚ (x^h)) := minpoly.irreducible (Algebra.IsIntegral.isIntegral _)
      let : Fact (((minpoly ℚ (x^h)).map (algebraMap ℚ K)).Splits) :=
        ⟨Normal.splits inferInstance _⟩
      let β : (minpoly ℚ (x^h)).rootSet K :=
        ⟨x^h,(mem_rootSet_of_ne hp'.ne_zero).mpr (minpoly.aeval _ _)⟩
      exact (map_ne_zero_iff _ f.incl.injective).mpr
        (pow_ne_zero _ (Rank.nonzero_roots hp' (β := β) (pow_ne_zero _ hn) i))
    · rw [map_pow,norm_pow]
      exact one_lt_pow₀ hx hp.ne'

theorem good_iff (hX : 1 < X) (hk : 0 < k) (hD : ∀ i, 0 < D i)
    (hi : Function.Injective D) {x : K} (he : f.incl x = X)
    (hM : 0 < Rank.collapse f.incl x → Rank.collapse f.incl x ∣ f.M) :
    f.Good ↔ BelowThreshold f.incl x k := by
  have hn : x ≠ 0 := by
    intro h
    rw [h,map_zero] at he
    have hh : (0 : ℝ) = X := by exact_mod_cast he
    exact (zero_lt_one.trans hX).ne hh
  constructor
  · intro hg
    rw [below_iff _ hn]
    intro hint hp
    have H := (goodAt_iff HP HT f hX hk hD hi he hint rfl (hM hp) 0).mp (hg 0 f.pos)
    rwa [rows_zero] at H
  · intro ht
    by_cases hex : ∃ n, Exceptional f.incl x n
    · obtain ⟨n,H⟩ := hex
      obtain ⟨hn',hint,hd⟩ := (exceptional_iff _ hn n).mp H
      have hp := Nat.pos_of_dvd_of_pos hd hn'
      intro c _
      rw [goodAt_iff HP HT f hX hk hD hi he hint rfl (hM hp)]
      apply lt_of_le_of_lt _ ((below_iff _ hn).mp ht hint hp)
      exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)
    · exact f.power_good D hX hD hi he hex

end RPH.Sparse

namespace RPH.Sparse
open RPH.Covers RPH.Series RPH.VojtaUse

theorem reduction (HP : PairRegular) (HT : ProductRegular)
    (hp : BranchPurity) (hc : Splitting.Comparison)
    (hs : OAI.NumberTheory.Vojta.Setup) (hv : Truncated) (hr : LogForm.RegularFactorial)
    {X : ℝ} {k : ℕ} (hX : 1 < X) (ha : IsAlgebraic ℚ X) (hk : 0 < k)
    (D : Fin k → ℕ) (hD : ∀ i, 0 < D i) (hi : Function.Injective D)
    (u : ℕ → Fin k → ℤ) (hu : BoundedRounding (powerTuple X D) u) :
    (Main.below X k ↔ UH ℚ u) ∧ (UH ℚ u ↔ AllUH u) ∧ (AllUH u ↔ Uniform (powerTuple X D)) := by
  obtain ⟨L,_,_,f,x,he,hd⟩ := frame hX ha D
  let _ := f.galois
  rw [Main.threshold_iff he hX,← good_iff HP HT f hX hk hD hi he
    (fun h => (dvd_mul_left _ _).trans (hd h))]
  exact Main.tuple hp hc hs hv hr f hu

end RPH.Sparse
