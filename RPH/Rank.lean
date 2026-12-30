module

public import RPH.Torus
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.Tactic.Linarith

@[expose] public section


/-! Residue classes in the consecutive-power problem, and the integer
relations modulo torsion on Pisot and Salem conjugates. -/
noncomputable section
open Finset Polynomial
namespace RPH.Rank

theorem below {h k r : ℕ} (hk : k < r) (c : ℕ) :
    k / (h / Nat.gcd h c) ≤ k ∧ k / (h / Nat.gcd h c) < r :=
  ⟨Nat.div_le_self k _, lt_of_le_of_lt (Nat.div_le_self k _) hk⟩

theorem step_pos {h : ℕ} (hh : 0 < h) (c : ℕ) : 0 < h / Nat.gcd h c :=
  Nat.div_pos (Nat.le_of_dvd hh (Nat.gcd_dvd_left h c)) (Nat.gcd_pos_of_pos_left c hh)

theorem survives {h : ℕ} (hh : 0 < h) (j c : ℕ) :
    h ∣ j * c ↔ h / Nat.gcd h c ∣ j := by
  have hd := Nat.gcd_pos_of_pos_left c hh
  have H := Nat.coprime_div_gcd_div_gcd hd
  rw [← H.dvd_mul_right, Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left h c) hd,
    mul_left_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_right h c)]

theorem surviving_indices {h : ℕ} (hh : 0 < h) (k c : ℕ) :
    {j ∈ Icc 1 k | h ∣ j * c} =
      (Icc 1 (k / (h / Nat.gcd h c))).image (fun i => i * (h / Nat.gcd h c)) := by
  have hu := step_pos hh c
  ext j
  simp only [mem_filter, mem_Icc, mem_image, survives hh, Nat.le_div_iff_mul_le hu]
  constructor
  · rintro ⟨⟨hj, hk⟩, i, hi⟩
    rw [mul_comm] at hi
    exact ⟨i, ⟨Nat.pos_of_dvd_of_pos (dvd_mul_right _ _ : i ∣ i * (h / Nat.gcd h c))
      (hi ▸ hj), hi ▸ hk⟩, hi.symm⟩
  · rintro ⟨i, ⟨hi, hk⟩, rfl⟩
    exact ⟨⟨Nat.mul_pos hi hu, hk⟩, dvd_mul_left _ _⟩

theorem surviving_count {h : ℕ} (hh : 0 < h) (k c : ℕ) :
    #{j ∈ Icc 1 k | h ∣ j * c} = k / (h / Nat.gcd h c) := by
  rw [surviving_indices hh, card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
  intro i _ j _ he
  exact Nat.mul_right_cancel (step_pos hh c) he

theorem surviving_below {h k r : ℕ} (hh : 0 < h) (hk : k < r) (c : ℕ) :
    #{j ∈ Icc 1 k | h ∣ j * c} < r := by
  rw [surviving_count hh]
  exact (below (h := h) hk c).2

theorem surviving_zero {h : ℕ} (k : ℕ) :
    #{j ∈ Icc 1 k | h ∣ j * 0} = k := by
  simp [Nat.card_Icc]

theorem survives_iff_shifts {K : Type} [Field K] (T : Finset K)
    {x : K} (hx : x ≠ 0) (j c : ℕ) :
    T.lcm orderOf ∣ j * c ↔ ∀ ζ ∈ T, (ζ * x) ^ (j * c) = x ^ (j * c) := by
  rw [Finset.lcm_dvd_iff]
  simp only [orderOf_dvd_iff_pow_eq_one, mul_pow]
  exact forall_congr' fun ζ => forall_congr' fun _ => by
    rw [← mul_left_inj' (pow_ne_zero (j * c) hx), one_mul]

variable {K : Type} [Field K] {ι : Type} [Fintype ι]

/-- A relation modulo torsion gives a vanishing linear combination
of logarithmic moduli at every embedding. -/
theorem log_relation (s : K →+* ℂ) {b : ι → K} (hb : ∀ i, b i ≠ 0)
    {a : ι → ℤ} (hr : IsOfFinOrder (∏ i, b i ^ a i)) :
    ∑ i, (a i : ℝ) * Real.log ‖s (b i)‖ = 0 := by
  obtain ⟨n, hn, hem⟩ := hr.exists_pow_eq_one
  have h : IsOfFinOrder (s (∏ i, b i ^ a i)) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← map_pow, hem, map_one]⟩
  have hz := congrArg Real.log h.norm_eq_one
  rw [map_prod, norm_prod, Real.log_prod, Real.log_one] at hz
  · simpa only [map_zpow₀, norm_zpow, Real.log_zpow] using hz
  · intro i _
    exact norm_ne_zero_iff.mpr ((map_ne_zero_iff s s.injective).mpr
      (zpow_ne_zero _ (hb i)))

theorem log_product (s : K →+* ℂ) {b : ι → K} (hb : ∀ i, b i ≠ 0) :
    Real.log ‖s (∏ i, b i)‖ = ∑ i, Real.log ‖s (b i)‖ := by
  rw [map_prod, norm_prod, Real.log_prod]
  intro i _
  exact norm_ne_zero_iff.mpr ((map_ne_zero_iff s s.injective).mpr (hb i))

theorem max_row {a w : ι → ℝ} (i : ι) (hm : ∀ j, a j ≤ a i)
    (hw : ∀ j, j ≠ i → w j < 0) (he : ∑ j, a j * w j = 0) :
    (0 < ∑ j, w j → a i ≤ 0) ∧
    (∑ j, w j = 0 → ∀ j, a j = a i) := by
  have h (j : ι) (_ : j ∈ (univ : Finset ι)) : 0 ≤ (a j - a i) * w j := by
    by_cases hj : j = i
    · simp [hj]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hm j)) (hw j hj).le
  have H : (∑ j, (a j - a i) * w j) = -(a i * ∑ j, w j) := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, he, zero_sub]
  constructor
  · intro hp
    have hh := sum_nonneg h
    rw [H, neg_nonneg] at hh
    exact nonpos_of_mul_nonpos_left hh hp
  · intro heq j
    rw [heq, mul_zero, neg_zero] at H
    have hj := (sum_eq_zero_iff_of_nonneg h).mp H j (mem_univ _)
    by_cases hji : j = i
    · rw [hji]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hj).resolve_right (hw j hji).ne)


section Galois
variable [Algebra ℚ K] [Normal ℚ K] {p : ℚ[X]} [Fact ((p.map (algebraMap ℚ K)).Splits)]

/-- An automorphism and the induced permutation on the roots, chosen
to carry a specified conjugate to the distinguished root. -/
theorem send_root (hp : Irreducible p) (i β : p.rootSet K) :
    ∃ σ : K ≃ₐ[ℚ] K, ∃ e : Equiv.Perm (p.rootSet K),
      e i = β ∧ ∀ j, (e j).val = σ j.val := by
  obtain ⟨g, hg⟩ := (Gal.galAction_isPretransitive p K hp).exists_smul_eq i β
  obtain ⟨σ, rfl⟩ := Gal.restrict_surjective p K g
  exact ⟨σ, Gal.galActionHom p K (Gal.restrict p K σ), hg, Gal.galActionHom_restrict p K σ⟩

theorem nonzero_roots (hp : Irreducible p) {β : p.rootSet K} (hβ : β.val ≠ 0)
    (i : p.rootSet K) : i.val ≠ 0 := by
  obtain ⟨σ, e, he, h⟩ := send_root hp i β
  intro hi
  exact hβ (by rw [← he, h i, hi, map_zero])

theorem powers_injective (hp : Irreducible p) (s : K →+* ℂ) (β : p.rootSet K)
    (hβ : 1 < ‖s β.val‖) (hs : ∀ j : p.rootSet K, j ≠ β → ‖s j.val‖ ≤ 1)
    {n : ℕ} (hn : 0 < n) :
    Function.Injective (fun i : p.rootSet K => i.val ^ n) := by
  intro i j hij
  by_contra hne
  obtain ⟨σ, e, he, h⟩ := send_root hp i β
  have hj : e j ≠ β := by
    intro hje
    exact hne (e.injective (he.trans hje.symm))
  have hpow : ‖s β.val‖ ^ n = ‖s (e j).val‖ ^ n := by
    rw [← norm_pow, ← norm_pow, ← he, h, h, ← map_pow, ← map_pow, ← map_pow,
      ← map_pow, show i.val ^ n = j.val ^ n from hij]
  exact (ne_of_gt (pow_lt_pow_left₀ (lt_of_le_of_lt (hs _ hj) hβ)
    (norm_nonneg _) hn.ne')) hpow

theorem pisot_row (hp : Irreducible p) (s : K →+* ℂ) (β : p.rootSet K)
    (hβ : β.val ≠ 0) (hs : ∀ j : p.rootSet K, j ≠ β → ‖s j.val‖ < 1)
    {a : p.rootSet K → ℤ} (hr : IsOfFinOrder (∏ j : p.rootSet K, j.val ^ a j))
    (i : p.rootSet K) :
    ∃ w : p.rootSet K → ℝ,
      (∀ j, j ≠ i → w j < 0) ∧
      (∑ j, (a j : ℝ) * w j = 0) ∧
      ∑ j, w j = Real.log ‖s (∏ j : p.rootSet K, j.val)‖ := by
  obtain ⟨σ, e, he, h⟩ := send_root hp i β
  have hn := nonzero_roots hp hβ
  refine ⟨fun j => Real.log ‖s (σ j.val)‖, ?_, log_relation
    (s.comp σ.toRingHom) (b := fun i : p.rootSet K => i.val) hn hr, ?_⟩
  · intro j hj
    change Real.log ‖s (σ j.val)‖ < 0
    rw [← h j]
    exact Real.log_neg (norm_pos_iff.mpr ((map_ne_zero_iff s s.injective).mpr (hn _)))
      (hs _ (by rw [← he]; exact e.injective.ne hj))
  · rw [log_product s (b := fun i : p.rootSet K => i.val) hn]
    simpa only [h] using Equiv.sum_comp e (fun j => Real.log ‖s j.val‖)

/-- For a nonunit Pisot polynomial the conjugates are independent
even modulo roots of unity. The product is the signed constant term
of its monic normalization. -/
theorem pisot_nonunit (hp : Irreducible p) (s : K →+* ℂ) (β : p.rootSet K)
    (hβ : β.val ≠ 0) (hs : ∀ j : p.rootSet K, j ≠ β → ‖s j.val‖ < 1)
    (hN : 1 < ‖s (∏ j : p.rootSet K, j.val)‖)
    {a : p.rootSet K → ℤ} (hr : IsOfFinOrder (∏ j : p.rootSet K, j.val ^ a j)) :
    ∀ i, a i = 0 := by
  classical
  have hnon : (univ : Finset (p.rootSet K)).Nonempty := ⟨β, mem_univ _⟩
  have H (u : p.rootSet K → ℝ)
      (hu : ∀ i : p.rootSet K, ∃ w : p.rootSet K → ℝ,
        (∀ j, j ≠ i → w j < 0) ∧ (∑ j, u j * w j = 0) ∧ 0 < ∑ j, w j) :
      ∀ j, u j ≤ 0 := by
    obtain ⟨i, _, hi⟩ := exists_max_image _ u hnon
    obtain ⟨w, hw, he, hw'⟩ := hu i
    exact fun j => (hi j (mem_univ _)).trans
      ((max_row i (fun x => hi x (mem_univ _)) hw he).1 hw')
  intro j
  have hle : (a j : ℝ) ≤ 0 := by
    refine H (fun i => (a i : ℝ)) ?_ j
    intro i
    obtain ⟨w, hw, he, hsum⟩ := pisot_row hp s β hβ hs hr i
    exact ⟨w, hw, he, hsum.symm ▸ Real.log_pos hN⟩
  have hge : -(a j : ℝ) ≤ 0 := by
    refine H (fun i => -(a i : ℝ)) ?_ j
    intro i
    obtain ⟨w, hw, he, hsum⟩ := pisot_row hp s β hβ hs hr i
    exact ⟨w, hw, by simp only [neg_mul, sum_neg_distrib, he, neg_zero],
      hsum.symm ▸ Real.log_pos hN⟩
  exact_mod_cast le_antisymm hle (neg_nonpos.mp hge)

/-- In the Pisot unit case exactly the constant exponent vectors
give relations modulo torsion. -/
theorem pisot_unit (hp : Irreducible p) (s : K →+* ℂ) (β : p.rootSet K)
    (hβ : β.val ≠ 0) (hs : ∀ j : p.rootSet K, j ≠ β → ‖s j.val‖ < 1)
    (hN : (∏ j : p.rootSet K, j.val) ^ 2 = 1) (a : p.rootSet K → ℤ) :
    IsOfFinOrder (∏ j : p.rootSet K, j.val ^ a j) ↔ ∃ c : ℤ, ∀ j, a j = c := by
  classical
  constructor
  · intro hr
    obtain ⟨i, _, hi⟩ := exists_max_image univ (fun j => (a j : ℝ))
      (show (univ : Finset (p.rootSet K)).Nonempty from ⟨β, mem_univ _⟩)
    obtain ⟨w, hw, he, hsum⟩ := pisot_row hp s β hβ hs hr i
    have hnorm : IsOfFinOrder (s (∏ j : p.rootSet K, j.val)) :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by rw [← map_pow, hN, map_one]⟩
    rw [hnorm.norm_eq_one, Real.log_one] at hsum
    refine ⟨a i, fun j => ?_⟩
    exact_mod_cast (max_row (a := fun i => (a i : ℝ)) i
      (fun x => hi x (mem_univ _)) hw he).2 hsum j
  · rintro ⟨c, hc⟩
    simp only [hc, prod_zpow]
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hN, one_zpow]⟩

/-- Any injective choice of at most one root per reciprocal pair of a
Salem polynomial is independent modulo torsion. -/
theorem salem_representatives (hp : Irreducible p) (s : K →+* ℂ) (β : p.rootSet K)
    (hβ : 1 < ‖s β.val‖)
    (hs : ∀ j : p.rootSet K, j ≠ β → j.val ≠ β.val⁻¹ → ‖s j.val‖ = 1)
    (b : ι → p.rootSet K) (hi : Function.Injective b)
    (hb : ∀ i j, i ≠ j → (b i).val ≠ (b j).val⁻¹)
    {a : ι → ℤ} (hr : IsOfFinOrder (∏ j, (b j).val ^ a j)) :
    ∀ i, a i = 0 := by
  intro i
  obtain ⟨σ, e, he, h⟩ := send_root hp (b i) β
  have hn : β.val ≠ 0 := by intro hzero; simp [hzero] at hβ; exact (not_lt_of_ge zero_le_one) hβ
  have H := log_relation (s.comp σ.toRingHom) (b := fun j => (b j).val)
    (fun j => nonzero_roots hp hn (b j)) hr
  change ∑ j, (a j : ℝ) * Real.log ‖s (σ (b j).val)‖ = 0 at H
  rw [sum_eq_single i] at H
  · rw [← h, he] at H
    exact_mod_cast (mul_eq_zero.mp H).resolve_right (Real.log_pos hβ).ne'
  · intro j _ hji
    have h₁ : e (b j) ≠ β := by rw [← he]; exact e.injective.ne (hi.ne hji)
    have h₂ : (e (b j)).val ≠ β.val⁻¹ := by
      rw [← he, h, h, ← map_inv₀]
      exact σ.injective.ne (hb j i hji)
    rw [← h, hs _ h₁ h₂, Real.log_one, mul_zero]
  · simp



theorem reciprocal_roots (hp : Irreducible p) (s : K →ₐ[ℚ] ℂ) (γ : p.rootSet K)
    (hγ : ‖s γ.val‖ = 1) (i : p.rootSet K) : i.val⁻¹ ∈ p.rootSet K := by
  have hconj := rootSet_mapsTo (Complex.conjAe.restrictScalars ℚ).toAlgHom
    (rootSet_mapsTo s γ.property)
  have hγ' : γ.val⁻¹ ∈ p.rootSet K := by
    apply (mem_rootSet_of_ne hp.ne_zero).mpr
    apply s.injective
    change s ((aeval (γ.val⁻¹)) p) = s 0
    rw [← aeval_algHom_apply s, map_inv₀, Complex.inv_eq_conj hγ, map_zero]
    exact aeval_eq_zero_of_mem_rootSet hconj
  obtain ⟨σ, e, he, h⟩ := send_root hp γ i
  rw [← he, h, ← map_inv₀]
  exact rootSet_mapsTo σ.toAlgHom hγ'

theorem salem_unit_norm (hp : Irreducible p) (s : K →ₐ[ℚ] ℂ) (β : p.rootSet K)
    (hβ : 1 < ‖s β.val‖) (hs : ∀ j : p.rootSet K, j ≠ β → ‖s j.val‖ ≤ 1)
    (γ : p.rootSet K) (hγ : ‖s γ.val‖ = 1)
    (i : p.rootSet K) (hi : i ≠ β) (hi' : i.val ≠ β.val⁻¹) : ‖s i.val‖ = 1 := by
  have hn : β.val ≠ 0 := by
    intro he; rw [he, map_zero, norm_zero] at hβ; exact (not_lt_of_ge zero_le_one) hβ
  let j : p.rootSet K := ⟨i.val⁻¹, reciprocal_roots hp s γ hγ i⟩
  have hne : j ≠ β := by
    intro he
    apply hi'
    rw [← he]
    exact (inv_inv _).symm
  have hj : ‖s i.val⁻¹‖ ≤ 1 := hs j hne
  rw [map_inv₀, norm_inv, inv_le_one₀ (norm_pos_iff.mpr
    ((map_ne_zero_iff s s.injective).mpr (nonzero_roots hp hn i)))] at hj
  exact le_antisymm (hs _ hi) hj

theorem no_self_inverse (hp : Irreducible p) (s : K →ₐ[ℚ] ℂ) (β : p.rootSet K)
    (hβ : 1 < ‖s β.val‖) (i : p.rootSet K) : i.val⁻¹ ≠ i.val := by
  obtain ⟨σ,e,he,h⟩ := send_root hp i β
  intro hi
  have hh : ‖s β.val‖⁻¹ = ‖s β.val‖ := by
    rw [← norm_inv, ← map_inv₀, ← he, h, ← map_inv₀, hi]
  exact (not_lt_of_ge ((inv_le_one₀ (zero_lt_one.trans hβ)).mpr hβ.le)) (hh.symm ▸ hβ)

/-- Split a finite set into the two sides of a fixed-point-free involution. -/
theorem split_pairs (v : ι → ι) (hv : Function.Involutive v) (hn : ∀ i, v i ≠ i) :
    Fintype.card ι = 2 * (Fintype.card ι / 2) ∧
    ∃ b : Fin (Fintype.card ι / 2) → ι, Function.Injective b ∧
      (∀ i j, b i ≠ v (b j)) ∧ ∀ x, ∃ j, x = b j ∨ x = v (b j) := by
  classical
  let e := Fintype.equivFin ι
  let P := fun i => e i < e (v i)
  have hP : ∀ i, P (v i) ↔ ¬P i := by
    intro i
    simp only [P, hv i, not_lt]
    exact ⟨fun h => h.le, fun h => h.lt_of_ne (e.injective.ne (hn i))⟩
  let g : {i // P i} ≃ {i // ¬ P i} :=
    ⟨fun i => ⟨v i.val, (hP _).mp (show P (v (v i.val)) from (hv i.val).symm ▸ i.property)⟩,
      fun i => ⟨v i.val, (hP _).mpr i.property⟩,
      fun i => Subtype.ext (hv _), fun i => Subtype.ext (hv _)⟩
  have hc := Fintype.card_congr g
  rw [Fintype.card_subtype_compl] at hc
  have hk := Fintype.card_subtype_le P
  have hd : Fintype.card {i // P i} = Fintype.card ι / 2 := by omega
  let r := (Fintype.equivFinOfCardEq hd).symm
  refine ⟨by omega, fun j => (r j).val, Subtype.val_injective.comp r.injective, ?_, ?_⟩
  · intro i j he
    have hi := (r i).property
    dsimp only at he
    rw [he, hP] at hi
    exact hi (r j).property
  · intro x
    by_cases hx : P x
    · obtain ⟨j,hj⟩ := r.surjective ⟨x,hx⟩
      exact ⟨j, Or.inl (congrArg Subtype.val hj).symm⟩
    obtain ⟨j,hj⟩ := r.surjective ⟨v x,(hP _).mpr hx⟩
    exact ⟨j, Or.inr (by dsimp only; rw [hj]; exact (hv x).symm)⟩

theorem salem_rank (hp : Irreducible p) (s : K →ₐ[ℚ] ℂ) (β : p.rootSet K)
    (hβ : 1 < ‖s β.val‖) (hs : ∀ j : p.rootSet K, j ≠ β → ‖s j.val‖ ≤ 1)
    (γ : p.rootSet K) (hγ : ‖s γ.val‖ = 1) :
    p.natDegree = 2 * (p.natDegree / 2) ∧
    ∃ b : Fin (p.natDegree / 2) → p.rootSet K,
      (∀ i : p.rootSet K, ∃ j, i.val = (b j).val ∨ i.val = (b j).val⁻¹) ∧
      ∀ a : Fin (p.natDegree / 2) → ℤ, IsOfFinOrder (∏ j, (b j).val ^ a j) →
        ∀ i, a i = 0 := by
  let v := fun i : p.rootSet K => (⟨i.val⁻¹,reciprocal_roots hp s γ hγ i⟩ : p.rootSet K)
  have hv : Function.Involutive v := fun i => Subtype.ext (inv_inv i.val)
  have hn (i) : v i ≠ i := fun he => no_self_inverse hp s β hβ i (congrArg Subtype.val he)
  have H := split_pairs v hv hn
  rw [card_rootSet_eq_natDegree hp.separable (Fact.out : (p.map (algebraMap ℚ K)).Splits)] at H
  obtain ⟨hd,b,hbi,hb,hall⟩ := H
  refine ⟨hd,b,?_,fun _ => salem_representatives hp s.toRingHom β hβ
    (salem_unit_norm hp s β hβ hs γ hγ) b hbi (fun i j _ he => hb i j (Subtype.ext he))⟩
  intro i
  obtain ⟨j,hj⟩ := hall i
  exact ⟨j, hj.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩

end Galois

open scoped Classical
section Integer
variable [NumberField K] [IsGalois ℚ K] {p : ℚ[X]} [Fact ((p.map (algebraMap ℚ K)).Splits)]

theorem fixed_integer {z : K} (hz : IsIntegral ℤ z) (hfix : ∀ σ : K ≃ₐ[ℚ] K, σ z = z) :
    ∃ u : ℤ, (u : K) = z := by
  obtain ⟨q, rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed z).mpr hfix
  obtain ⟨u, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_algebraMap_iff.mp hz)
  exact ⟨u, by simp⟩

omit [IsGalois ℚ K] in
theorem fixes_product (σ : K ≃ₐ[ℚ] K) :
    σ (∏ i : p.rootSet K, i.val) = ∏ i : p.rootSet K, i.val := by
  rw [map_prod]
  simpa only [Gal.galActionHom_restrict] using Equiv.prod_comp
    (Gal.galActionHom p K (Gal.restrict p K σ)) (fun i : p.rootSet K => i.val)

theorem integral_roots (hp : Irreducible p) {β : p.rootSet K} (hi : IsIntegral ℤ β.val)
    (i : p.rootSet K) : IsIntegral ℤ i.val := by
  obtain ⟨σ, e, he, h⟩ := send_root hp β i
  rw [← he, h]
  exact hi.map σ

theorem integral_product (hp : Irreducible p) {β : p.rootSet K} (hi : IsIntegral ℤ β.val) :
    ∃ u : ℤ, (u : K) = ∏ i : p.rootSet K, i.val :=
  fixed_integer (IsIntegral.prod _ fun i _ => integral_roots hp hi i) (fixes_product (p := p))

theorem product_unit_iff (hp : Irreducible p) {β : p.rootSet K}
    (hβ : β.val ≠ 0) (hi : IsIntegral ℤ β.val) :
    (∏ i : p.rootSet K, i.val)^2 = 1 ↔ IsIntegral ℤ β.val⁻¹ := by
  classical
  let f := fun i : p.rootSet K => i.val
  obtain ⟨u, hu⟩ := integral_product hp hi
  constructor
  · intro hs
    let t := (∏ i ∈ univ.erase β, f i) * ∏ i, f i
    have he : β.val * t = 1 := by
      dsimp only [t]
      rw [← mul_assoc, mul_prod_erase _ f (mem_univ _), ← pow_two]
      exact hs
    rw [show β.val⁻¹ = t from by rw [← one_mul (β.val⁻¹), ← he, mul_comm β.val,
      mul_assoc, mul_inv_cancel₀ hβ, mul_one]]
    exact (IsIntegral.prod f fun i _ => integral_roots hp hi i).mul
      (IsIntegral.prod f fun i _ => integral_roots hp hi i)
  · intro h
    have hrad : IsIntegral ℤ (∏ i : p.rootSet K, i.val)⁻¹ := by
      rw [← prod_inv_distrib]
      apply IsIntegral.prod
      intro i _
      obtain ⟨σ, e, he, hh⟩ := send_root hp β i
      rw [← he, hh, ← map_inv₀]
      exact h.map σ
    obtain ⟨v, hv⟩ := fixed_integer hrad (fun σ => by rw [map_inv₀, fixes_product])
    have hmul : (u : K) * (v : K) = 1 := by
      rw [hu, hv, mul_inv_cancel₀ (prod_ne_zero_iff.mpr fun i _ => nonzero_roots hp hβ i)]
    have hunit : IsUnit u := isUnit_iff_exists_inv.mpr ⟨v, by exact_mod_cast hmul⟩
    rw [← hu]
    rcases Int.isUnit_iff.mp hunit with hu | hu <;> simp [hu]

/-- Integer exponent relations are classified using just the integral
element and the moduli of its conjugates. -/
theorem pisot_relations (hp : Irreducible p) (s : K →+* ℂ) (β : p.rootSet K)
    (hβ : 1 < ‖s β.val‖) (hi : IsIntegral ℤ β.val)
    (hs : ∀ j : p.rootSet K, j ≠ β → ‖s j.val‖ < 1) (a : p.rootSet K → ℤ) :
    IsOfFinOrder (∏ j : p.rootSet K, j.val ^ a j) ↔
      (if IsIntegral ℤ β.val⁻¹ then ∃ c : ℤ, ∀ j, a j = c else ∀ j, a j = 0) := by
  classical
  have hn : β.val ≠ 0 := by
    intro he; rw [he, map_zero, norm_zero] at hβ; exact (not_lt_of_ge zero_le_one) hβ
  split
  · rename_i h
    exact pisot_unit hp s β hn hs ((product_unit_iff hp hn hi).mpr h) a
  rename_i h
  obtain ⟨u,hu⟩ := integral_product hp hi
  have hu0 : u ≠ 0 := by
    intro he
    apply prod_ne_zero_iff.mpr (fun i _ => nonzero_roots hp hn i)
    exact hu.symm.trans (by rw [he, Int.cast_zero])
  have hu1 : 1 < |u| := by
    refine lt_of_le_of_ne (Int.one_le_abs hu0) (fun he => h ?_)
    apply (product_unit_iff hp hn hi).mp
    rw [← hu]
    rcases Int.isUnit_iff.mp (Int.isUnit_iff_abs_eq.mpr he.symm) with h' | h' <;> simp [h']
  constructor
  · apply pisot_nonunit hp s β hn hs
    rw [← hu, map_intCast, Complex.norm_intCast]
    exact_mod_cast hu1
  · intro he
    simp [he]
end Integer

section Residues
open NumberField IsDedekindDomain
open scoped Classical
variable [NumberField K] {k : ℕ}

/-- The least positive collapse exponent, or zero if a growing conjugate
has a quotient of infinite order. -/
def collapse (s : K →ₐ[ℚ] ℂ) (x : K) : ℕ :=
  (univ.filter fun σ : K ≃ₐ[ℚ] K => 1 < ‖s (σ x)‖).lcm
    fun σ => orderOf (σ x / x)

theorem collapse_dvd (s : K →ₐ[ℚ] ℂ) {x : K} (hx : x ≠ 0) (n : ℕ) :
    collapse s x ∣ n ↔ ∀ σ : K ≃ₐ[ℚ] K, 1 < ‖s (σ x)‖ → σ (x ^ n) = x ^ n := by
  simp only [collapse, Finset.lcm_dvd_iff, mem_filter, mem_univ, true_and,
    orderOf_dvd_iff_pow_eq_one, div_pow, div_eq_one_iff_eq (pow_ne_zero _ hx), map_pow]

theorem collapse_pos (s : K →ₐ[ℚ] ℂ) (x : K) :
    0 < collapse s x ↔ ∀ σ : K ≃ₐ[ℚ] K, 1 < ‖s (σ x)‖ → IsOfFinOrder (σ x / x) := by
  simp only [Nat.pos_iff_ne_zero, collapse, Finset.lcm_ne_zero_iff, mem_filter, mem_univ,
    true_and, ← orderOf_pos_iff]

/-- Agreement of two local coefficients on any surviving coordinate
when the first coefficient comes from an archimedean chart. -/
theorem arch_chart (s : K →ₐ[ℚ] ℂ) {x : K} (hx : x ≠ 0) (hint : IsIntegral ℤ x)
    {M c : ℕ} (hM : collapse s x ∣ M) (i : Fin k) (hc : collapse s x ∣ (i.val+1)*c)
    {y : K} (σ : K ≃ₐ[ℚ] K) (hy : σ y = (x ^ (i.val+1)) ^ M)
    (w : Place K) (hw : grows s w y) :
    chart (fun j : Fin k => x ^ (j.val+1)) M c w y i =
      σ.symm ((x ^ (i.val+1)) ^ c) := by
  have hy' : y = σ.symm (x ^ ((i.val+1)*M)) := by rw [pow_mul, ← hy, σ.symm_apply_apply]
  cases w with
  | inr v =>
    have hyI : IsIntegral ℤ y := hy' ▸ (hint.pow _).map σ.symm
    exact False.elim ((not_lt_of_ge (v.valuation_le_one (K := K) (⟨y,hyI⟩ : 𝓞 K))) hw)
  | inl τ =>
    let e := σ.symm.trans τ
    have hg : 1 < ‖s (e x)‖ := by
      by_contra! h
      apply (not_lt_of_ge (pow_le_one₀ (norm_nonneg _) h (n := (i.val+1)*M)))
      rw [← norm_pow, ← map_pow, ← map_pow]
      change 1 < ‖s (τ (σ.symm (x ^ ((i.val+1)*M))))‖
      rw [← hy']
      exact hw
    have hpow : τ y = (x ^ (i.val+1)) ^ M := by
      rw [hy', ← pow_mul]
      exact (collapse_dvd s hx _).mp (dvd_mul_of_dvd_right hM _) e hg
    change (if τ y = (x ^ (i.val+1)) ^ M then τ.symm ((x ^ (i.val+1)) ^ c) else 0) = _
    rw [ite_eq_left hpow, ← pow_mul]
    apply τ.injective
    rw [τ.apply_symm_apply]
    exact ((collapse_dvd s hx _).mp hc e hg).symm

theorem survivor_zero (s : K →ₐ[ℚ] ℂ) {x : K} (hx : x ≠ 0) (hint : IsIntegral ℤ x)
    {M c : ℕ} (hM : collapse s x ∣ M) (i : Fin k) (hc : collapse s x ∣ (i.val+1)*c)
    {z : Fin k → K}
    (hz : z ∈ differences s (fun j : Fin k => x ^ (j.val+1)) M c) :
    z i = 0 := by
  let b := fun j : Fin k => x ^ (j.val+1)
  have equiv (y : K) (v w : Place K) (hv : grows s v y) (hw : grows s w y)
      (hn : chart b M c v y i ≠ 0) : chart b M c v y i = chart b M c w y i := by
    cases v with
    | inr _ => exact False.elim (hn rfl)
    | inl σ =>
      by_cases hy : σ y = (x ^ (i.val+1)) ^ M
      · exact (arch_chart s hx hint hM i hc σ hy _ hv).trans
          (arch_chart s hx hint hM i hc σ hy _ hw).symm
      · exact False.elim (hn (ite_eq_right hy))
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y,v,w,hv,hw,rfl⟩ := hz
    rw [Pi.sub_apply]
    apply sub_eq_zero.mpr
    by_cases hn : chart b M c v y i = 0
    · by_cases hn' : chart b M c w y i = 0
      · exact hn.trans hn'.symm
      exact (equiv y w v hw hv hn').symm
    exact equiv y v w hv hw hn
  | zero => rfl
  | add _ _ _ _ hx hy => simp [hx, hy]
  | smul _ _ _ hx => simp [hx]

theorem lost_coordinate (s : K →ₐ[ℚ] ℂ) {x : K} (hx : 1 < ‖s x‖)
    {M c : ℕ} (hm : 0 < M) (hM : collapse s x ∣ M) (i : Fin k)
    (hc : ¬collapse s x ∣ (i.val+1)*c) :
    Pi.single i (1 : K) ∈ differences s (fun j : Fin k => x ^ (j.val+1)) M c := by
  have hne : x ≠ 0 := by intro he; rw [he, map_zero, norm_zero] at hx; exact (not_lt_of_ge zero_le_one) hx
  rw [collapse_dvd s hne] at hc
  push Not at hc
  obtain ⟨σ, hg, hσ⟩ := hc
  let b := fun j : Fin k => x ^ (j.val+1)
  have hy : σ (b i ^ M) = b i ^ M := by
    dsimp [b]
    rw [← pow_mul]
    exact (collapse_dvd s hne _).mp (dvd_mul_of_dvd_right hM _) σ hg
  have hr : b i ^ c - σ.symm (b i ^ c) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro hh
    apply hσ
    rw [pow_mul]
    exact (congrArg σ hh).trans (σ.apply_symm_apply _)
  have hv : 1 < ‖s (b i ^ M)‖ := by
    dsimp [b]
    rw [map_pow, norm_pow, map_pow, norm_pow]
    exact one_lt_pow₀ (one_lt_pow₀ hx (Nat.succ_ne_zero _)) hm.ne'
  have hw : grows s (.inl σ) (b i ^ M) := by change 1 < ‖s (σ (b i ^ M))‖; rwa [hy]
  rw [← Submodule.smul_mem_iff _ hr]
  apply Submodule.subset_span
  refine ⟨b i ^ M, .inl AlgEquiv.refl, .inl σ, hv, hw, ?_⟩
  change _ = chart b M c (.inl AlgEquiv.refl) (b i ^ M) - chart b M c (.inl σ) (b i ^ M)
  funext j
  by_cases he : j = i
  · subst j; simp [chart, hy]
  · have hpow : b i ^ M ≠ b j ^ M := by
      intro heq
      apply he
      have hh := congrArg (fun z => ‖s z‖) heq
      simp only [b, map_pow, norm_pow] at hh
      have hd : ‖s x‖ ^ (i.val + 1) = ‖s x‖ ^ (j.val + 1) :=
        (pow_left_inj₀ (by positivity) (by positivity) hm.ne').mp hh
      exact Fin.ext (Nat.add_right_cancel ((pow_right_strictMono₀ hx).injective hd).symm)
    simp [chart, hy, hpow, he]

/-- A membership characterization of the actual local difference space.
Coordinates of a vector in W vanish exactly where forced by h | jc. -/
theorem differences_iff (s : K →ₐ[ℚ] ℂ) {x : K} (hx : 1 < ‖s x‖) (hint : IsIntegral ℤ x)
    {M c : ℕ} (hm : 0 < M) (hM : collapse s x ∣ M) (z : Fin k → K) :
    z ∈ differences s (fun j : Fin k => x ^ (j.val+1)) M c ↔
      ∀ i : Fin k, collapse s x ∣ (i.val+1)*c → z i = 0 := by
  have hne : x ≠ 0 := by intro he; rw [he, map_zero, norm_zero] at hx; exact (not_lt_of_ge zero_le_one) hx
  constructor
  · exact fun hz i hc => survivor_zero s hne hint hM i hc hz
  · intro H
    rw [← univ_sum_single z]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : collapse s x ∣ (i.val+1)*c
    · rw [H i hi, Pi.single_zero]
      exact Submodule.zero_mem _
    simpa only [← Pi.single_smul', smul_eq_mul, mul_one] using
      (differences s (fun j : Fin k => x ^ (j.val+1)) M c).smul_mem
        (z i) (lost_coordinate s hx hm hM i hi)

theorem single_growing_power (s : K →ₐ[ℚ] ℂ) {x : K} (hx : x ≠ 0)
    {n : ℕ} (hn : 0 < n) :
    collapse s x ∣ n ↔
      ∀ σ : K ≃ₐ[ℚ] K, σ (x^n) ≠ x^n → ‖s (σ (x^n))‖ ≤ 1 := by
  rw [collapse_dvd s hx]
  constructor
  · intro H σ hσ
    rw [map_pow, map_pow, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (le_of_not_gt fun h => hσ (H σ h))
  · intro H σ h
    by_contra he
    have he' := H σ he
    rw [map_pow, map_pow, norm_pow] at he'
    exact (not_lt_of_ge he') (one_lt_pow₀ h hn.ne')

theorem power_exponents_eq (s : K →ₐ[ℚ] ℂ) {x : K} (hx : 1 < ‖s x‖)
    {a b : ℕ} (σ : K ≃ₐ[ℚ] K) (he : σ (x ^ a) = x ^ b) : a = b := by
  have H : ∀ n : ℕ, (σ ^ n) (x ^ (a ^ n)) = x ^ (b ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ σ, AlgEquiv.mul_apply, pow_succ' a, pow_mul, map_pow, he, ← pow_mul,
        mul_comm b, pow_mul, map_pow, ih, ← pow_mul, pow_succ b]
  have hh := H (orderOf σ)
  rw [pow_orderOf_eq_one, AlgEquiv.one_apply] at hh
  have hh' := congrArg (fun y => ‖s y‖) hh
  simp only [map_pow, norm_pow] at hh'
  exact (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) (orderOf_pos σ).ne').mp
    ((pow_right_strictMono₀ hx).injective hh')

/-- If a growing conjugate has infinite-order quotient, all directions
are free for any finite set of distinct positive exponents. -/
theorem infinite_quotient (s : K →ₐ[ℚ] ℂ) {x : K} (hx : 1 < ‖s x‖)
    (hc : collapse s x = 0) {M : ℕ} (hm : 0 < M) (c : ℕ)
    (D : Fin k → ℕ) (hD : ∀ i, 0 < D i) (hi : Function.Injective D) :
    differences s (fun i => x ^ D i) M c = ⊤ := by
  have hn : x ≠ 0 := by intro he; rw [he, map_zero, norm_zero] at hx; exact (not_lt_of_ge zero_le_one) hx
  have h : ¬ 0 < collapse s x := hc ▸ lt_irrefl _
  rw [collapse_pos] at h
  push Not at h
  obtain ⟨σ,hg,hσ⟩ := h
  apply top_unique
  rw [← (Pi.basisFun K (Fin k)).span_eq, Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  let b := fun j => x ^ D j
  have different (j) : σ (b i ^ M) ≠ b j ^ M := by
    dsimp [b]
    rw [← pow_mul, ← pow_mul]
    intro he
    have hij := hi (Nat.mul_right_cancel hm (power_exponents_eq s hx σ he))
    subst j
    apply hσ
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨D i*M, Nat.mul_pos (hD i) hm, ?_⟩
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hn), ← map_pow, he]
  have hv : grows s (.inl AlgEquiv.refl) (b i ^ M) := by
    change 1 < ‖s ((x ^ D i) ^ M)‖
    rw [map_pow, norm_pow, map_pow, norm_pow]
    exact one_lt_pow₀ (one_lt_pow₀ hx (hD i).ne') hm.ne'
  have hw : grows s (.inl σ) (b i ^ M) := by
    change 1 < ‖s (σ ((x ^ D i) ^ M))‖
    simp only [map_pow, norm_pow]
    exact one_lt_pow₀ (one_lt_pow₀ hg (hD i).ne') hm.ne'
  rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ (pow_ne_zero c (pow_ne_zero (D i) hn))]
  apply Submodule.subset_span
  refine ⟨b i ^ M, .inl AlgEquiv.refl, .inl σ, hv, hw, ?_⟩
  funext j
  change (b i ^ c • Pi.basisFun K (Fin k) i) j =
    (chart b M c (.inl AlgEquiv.refl) (b i ^ M) - chart b M c (.inl σ) (b i ^ M)) j
  by_cases hij : i = j
  · subst j; simp [chart, -map_pow, different]
  · have hpow : b i ^ M ≠ b j ^ M := by
      intro he
      dsimp [b] at he
      rw [← pow_mul, ← pow_mul] at he
      exact hij (hi (Nat.mul_right_cancel hm (power_exponents_eq s hx AlgEquiv.refl he)))
    simp [chart, -map_pow, different, hpow, Ne.symm hij]

end Residues
end RPH.Rank
