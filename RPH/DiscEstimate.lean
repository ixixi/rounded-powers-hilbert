module

public import RPH.DiscIndex
public import RPH.SimplePrimeRad
public import RPH.Diagonal
public import RPH.RadicalFull

@[expose] public section


/-! Transfer to the field discriminant, retaining the full index. -/

noncomputable section
open Filter Finset Polynomial NumberField Module RPH.Groups RPH.SimplePrime
open scoped Classical Topology NumberField
namespace RPH.Disc

theorem simple_dvd {a b : ℤ} {I : ℕ} (ha : a ≠ 0) (he : a = (I:ℤ)^2 * b) :
    R1 a ∣ b.natAbs := by
  have h : a.natAbs = I^2 * b.natAbs := by
    rw [he,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  have hn : I^2 * b.natAbs ≠ 0 := h ▸ Int.natAbs_ne_zero.mpr ha
  have hb := right_ne_zero_of_mul hn
  refine dvd_trans (prod_dvd_prod_of_subset _ _ id ?_) (Nat.prod_primeFactors_dvd _)
  intro p hp
  obtain ⟨hpa,hp1⟩ := mem_filter.mp hp
  have hpr := Nat.prime_of_mem_primeFactors hpa
  apply Nat.mem_primeFactors.mpr
  refine ⟨hpr,(hpr.dvd_iff_one_le_factorization hb).mpr ?_,hb⟩
  rw [h,Nat.factorization_mul (left_ne_zero_of_mul hn) hb,Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hp1
  omega

theorem squeeze {a b : ℤ} {I : ℕ} (ha : a ≠ 0) (he : a = (I:ℤ)^2 * b) :
    logR1 a ≤ Real.log |(b : ℝ)| ∧ Real.log |(b : ℝ)| ≤ Real.log |(a : ℝ)| ∧
      Real.log (I:ℝ) = (Real.log |(a : ℝ)| - Real.log |(b : ℝ)|)/2 := by
  have hn : (I:ℤ)^2 * b ≠ 0 := he ▸ ha
  have hb : b ≠ 0 := right_ne_zero_of_mul hn
  have hi : I ≠ 0 := fun h => hn (by simp [h])
  have he' : |(b:ℝ)| = (b.natAbs : ℝ) := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  refine ⟨Real.log_le_log (Nat.cast_pos.mpr (R1_pos a)) ?_,?_⟩
  · rw [he']
    exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hb) (simple_dvd ha he)
  have hl : Real.log |(a : ℝ)| = 2 * Real.log (I:ℝ) + Real.log |(b : ℝ)| := by
    rw [he,Int.cast_mul,Int.cast_pow,Int.cast_natCast,abs_mul,abs_pow,abs_of_nonneg
      (Nat.cast_nonneg I),Real.log_mul (by positivity) (abs_ne_zero.mpr (Int.cast_ne_zero.mpr hb)),Real.log_pow]
    norm_num
  rw [hl]
  exact ⟨le_add_of_nonneg_left (mul_nonneg (by norm_num) (Real.log_natCast_nonneg I)),by ring⟩

theorem transfer {a b : ℕ → ℤ} {I : ℕ → ℕ} {L : ℝ}
    (ha : ∀ᶠ m in atTop, a m ≠ 0)
    (he : ∀ᶠ m in atTop, a m = (I m:ℤ)^2 * b m)
    (hl : Tendsto (fun m => Real.log |(a m : ℝ)| / m) atTop (𝓝 L))
    (hs : Sublinear id (fun m => logR1 (a m) - Real.log |(a m : ℝ)|)) :
    Tendsto (fun m => logR1 (a m) / m) atTop (𝓝 L) ∧
    Tendsto (fun m => Real.log |(b m : ℝ)| / m) atTop (𝓝 L) ∧
    Sublinear id (fun m => Real.log (I m:ℝ)) := by
  have h₁ : Tendsto (fun m => logR1 (a m) / m) atTop (𝓝 L) := by
    unfold Sublinear at hs
    simpa only [id_eq,sub_div,sub_add_cancel,zero_add] using hs.add hl
  have hspec := (ha.and he).mono (fun _ h => squeeze h.1 h.2)
  have h₂ : Tendsto (fun m => Real.log |(b m : ℝ)| / m) atTop (𝓝 L) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ hl ?_ ?_
    · exact hspec.mono (fun m h => div_le_div_of_nonneg_right h.1 (Nat.cast_nonneg m))
    · exact hspec.mono (fun m h => div_le_div_of_nonneg_right h.2.1 (Nat.cast_nonneg m))
  refine ⟨h₁,h₂,?_⟩
  have h := (hl.sub h₂).div_const 2
  rw [sub_self,zero_div] at h
  refine h.congr' ?_
  filter_upwards [hspec] with m hm
  rw [hm.2.2,id_eq,← sub_div,div_right_comm]

variable {d : ℕ}

/-- A field generated over the rationals by one of the roots. -/
structure RootData where
  K : Type
  [field : Field K]
  [number : NumberField K]
  a : K
attribute [instance] RootData.field RootData.number

def RootData.generated (r : RootData) (v : Fin d → ℤ) : Prop :=
  aeval r.a (rationalFamily v) = 0 ∧ Algebra.adjoin ℚ ({r.a} : Set r.K) = ⊤

def RootData.index (r : RootData) : ℕ :=
  if h : IsIntegral ℤ r.a then orderIndex (K := r.K) ⟨r.a,h⟩ else 0

theorem root_exists (v : Fin d → ℤ) (hi : Irreducible (rationalFamily v)) :
    ∃ r : RootData, r.generated v := by
  let P := rationalFamily v
  let : Fact (Irreducible P) := ⟨hi⟩
  let : Module.Finite ℚ (AdjoinRoot P) := Module.Finite.of_basis (AdjoinRoot.powerBasis hi.ne_zero).basis
  let : NumberField (AdjoinRoot P) := NumberField.of_module_finite ℚ _
  refine ⟨⟨AdjoinRoot P,AdjoinRoot.root P⟩,?_⟩
  constructor
  · exact (AdjoinRoot.aeval_eq P).trans AdjoinRoot.mk_self
  · exact (AdjoinRoot.powerBasis hi.ne_zero).adjoin_gen_eq_top

theorem root_formula (hd : 0 < d) {v : Fin d → ℤ} (hi : Irreducible (rationalFamily v))
    (r : RootData) (hg : r.generated v) :
    finrank ℚ r.K = d ∧ disc v = (r.index : ℤ)^2 * NumberField.discr r.K := by
  obtain ⟨hm,hn⟩ := Joint.shape hd (fun i => (v i : ℚ))
  have hmin := minpoly.eq_of_irreducible_of_monic hi hg.1 hm
  have hint : IsIntegral ℤ r.a := by
    refine ⟨monicFamily v,(Joint.shape hd v).1,?_⟩
    change aeval r.a (monicFamily v) = 0
    rw [← aeval_map_algebraMap ℚ,monic_map]
    exact hg.1
  have hr : finrank ℚ r.K = d := by
    rw [(PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral r.a) hg.2).finrank,
      PowerBasis.ofAdjoinEqTop_dim,← hmin]
    exact hn
  refine ⟨hr,?_⟩
  rw [RootData.index,dite_eq_left hint]
  exact index_formula v (K := r.K) ⟨r.a,hint⟩ hg.2 hmin hn

end RPH.Disc
