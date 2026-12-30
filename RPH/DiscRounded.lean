module

public import RPH.DiscScale
public import RPH.DiscEstimate
public import RPH.DiscReduced
public import RPH.JointRealFive

@[expose] public section


/-! Passage from fixed polynomials to bounded integral roundings. -/

noncomputable section
open Filter Polynomial NumberField RPH.Groups RPH.SimplePrime
open scoped Classical Topology NumberField
namespace RPH.Disc

variable {d : ℕ} {x : ℝ} {c : Fin d → ℤ} {v : ℕ → Fin d → ℤ}

theorem floor_rounded (x : ℝ) (c : Fin d → ℤ) : Rounded x c (rounded x c) := by
  refine ⟨1,fun m i => ?_⟩
  rw [rounded,← pow_mul,← pow_mul,mul_comm (i.val+1) m,
    abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  exact le_of_lt (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _))

theorem shifts (hv : Rounded x c v) :
    ∃ b : ℕ → Fin d → ℤ, (Set.range b).Finite ∧
      ∀ m i, v m i = c i * floorSeq (consecutive x d) m i + b m i := by
  obtain ⟨C,hC⟩ := hv
  let b : ℕ → Fin d → ℤ := fun m i => v m i - c i * floorSeq (consecutive x d) m i
  refine ⟨b,?_,fun m i => by simp [b]⟩
  let D (i : Fin d) : ℤ := ⌈C + |(c i:ℝ)|⌉
  apply (Set.Finite.pi (fun i => Set.finite_Icc (-D i) (D i))).subset
  rintro _ ⟨m,rfl⟩ i _
  have hh : |(b m i : ℝ)| ≤ C + |(c i : ℝ)| := by
    let t := (x^m)^(i.val+1)
    have e : (b m i : ℝ) = ((v m i:ℝ) - (c i:ℝ) * t) + (c i:ℝ) * (t - (⌊t⌋:ℝ)) := by
      simp only [b,floorSeq,consecutive,Int.cast_sub,Int.cast_mul,t,← pow_mul,
        mul_comm (i.val+1) m]
      ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add (hC m i) ?_)
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    exact mul_le_of_le_one_right (abs_nonneg _) (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le
  have he : |(b m i : ℝ)| ≤ (D i:ℝ) := hh.trans (Int.le_ceil _)
  have hf : |b m i| ≤ D i := by exact_mod_cast he
  exact abs_le.mp hf

theorem rounded_action (hu : Uniform (consecutive x d)) (hd : 0 < d)
    (hc : ∀ i, c i ≠ 0) (hv : Rounded x c v) :
    ∀ᶠ m in atTop, SymmetricGroup (v m) ∧ Irreducible (rationalFamily (v m)) := by
  obtain ⟨b,hb,he⟩ := shifts hv
  obtain ⟨ε,hε,h⟩ := fixed_perturbations hu hd c hc _ hb
  filter_upwards [h] with m hm
  have hs := hm (b m) (Set.mem_range_self m) (floorSeq (consecutive x d) m)
    (by rw [logError_floor]; positivity)
  rw [← funext (he m)] at hs
  exact ⟨hs,Radical.irreducible_of_full (Joint.shape hd _).1 (hs.1.symm ▸ hd) hs.2.1 hs.2.2⟩

theorem finite_choice {ι : Type} {b : ℕ → ι} (hb : (Set.range b).Finite)
    {g : ι → ℕ → ℝ} (hg : ∀ i, Sublinear id (g i)) :
    Sublinear id (fun m => g (b m) m) := by
  apply tendsto_def.mpr
  intro s hs
  have hh := (eventually_all_finite hb).mpr fun i _ => (hg i).eventually hs
  filter_upwards [hh] with m hm
  exact hm _ (Set.mem_range_self m)

theorem separable_iff (hd : 0 < d) (v : Fin d → ℤ) :
    disc v ≠ 0 ↔ (rationalFamily v).Separable := by
  let w : Fin d → ℂ := fun i => (v i : ℂ)
  obtain ⟨hm,he⟩ := Joint.shape hd w
  have hs := IsAlgClosed.splits (monicFamily w)
  obtain ⟨u,hu⟩ := Joint.enum_roots _ (hs.natDegree_eq_card_roots.symm.trans he)
  have hw := (hs.eq_prod_roots_of_monic hm).trans hu.symm
  have hw' : (rationalFamily v).map (algebraMap ℚ ℂ) = ∏ i, (X - C (u i)) := by
    rw [rationalFamily,monic_map]
    simpa only [map_intCast,w] using hw
  have hd' : (disc v : ℂ) = vand u ^ 2 := by
    change algebraMap ℤ ℂ (MvPolynomial.eval v (poly d)) = _
    rw [MvPolynomial.map_eval]
    change MvPolynomial.eval w (MvPolynomial.map (algebraMap ℤ ℂ) (poly d)) = _
    rw [poly_roots _ _ _ hw,vand_prod,← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => Finset.prod_pow _ _ _
  rw [← Int.cast_ne_zero (α := ℂ),hd',← separable_map (algebraMap ℚ ℂ),hw',
    separable_prod_X_sub_C_iff,← Matrix.det_vandermonde_ne_zero_iff]
  simp only [vand,ne_eq,pow_eq_zero_iff (by decide : 2 ≠ 0)]

theorem geometric_five : disc (fun _ : Fin 5 => 1) ≠ 0 := by
  rw [separable_iff (by decide)]
  have eq : rationalFamily (fun _ : Fin 5 => 1) * (X-1) = X^6 - C (1 : ℚ) := by
    norm_num [rationalFamily,monicFamily,Fin.sum_univ_succ]
    ring
  exact (separable_X_pow_sub_C (1:ℚ) (by norm_num : ((6:ℕ):ℚ) ≠ 0) one_ne_zero).of_dvd
    (dvd_of_mul_right_eq _ eq)

theorem split_five : disc splitFive ≠ 0 := by
  rw [separable_iff (by decide)]
  have h := Joint.splitFive_prod (1:ℚ)
  simp only [one_pow,mul_one] at h
  rw [rationalFamily,h,separable_prod_X_sub_C_iff]
  intro i j hij
  exact Fin.ext (Nat.cast_injective (add_right_cancel hij))

end RPH.Disc
