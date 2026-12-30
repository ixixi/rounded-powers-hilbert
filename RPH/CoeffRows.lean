module

public import RPH.CoeffFrame

@[expose] public section


/-! Rational linear forms, fixed fields, and the local difference space. -/
noncomputable section
open scoped Classical
open Finset IntermediateField
namespace RPH.Coeff
variable {k J c h : ℕ} {X : ℝ} {A : Fin J → Fin k → ℝ}
  {K : Type} [Field K] [NumberField K]

def row (K : Type) [Field K] [NumberField K] (l : Fin k → ℚ) :
    (Fin k → K) →ₗ[K] K := ∑ i, (l i : K) • LinearMap.proj i

theorem row_apply (l : Fin k → ℚ) (v : Fin k → K) : row K l v = ∑ i, (l i : K) * v i := by
  simp [row,LinearMap.sum_apply]

theorem row_commutes (σ : K ≃ₐ[ℚ] K) (l : Fin k → ℚ) (v : Fin k → K) :
    row K l (σ ∘ v) = σ (row K l v) := by
  simp [row_apply]

theorem row_single (l : Fin k → ℚ) (i : Fin k) : row K l (Pi.single i 1) = (l i : K) := by
  simp [row_apply,Pi.single_apply]

theorem transfer {L : Type} [Field L] [Algebra ℚ L] (s : L →ₐ[ℚ] ℂ) (x y : L) :
    y ∈ adjoin ℚ ({x} : Set L) ↔ s y ∈ adjoin ℚ ({s x} : Set ℂ) := by
  rw [← Set.image_singleton,← adjoin_map,IntermediateField.mem_map]
  exact ⟨fun hy => ⟨y,hy,rfl⟩,fun ⟨z,hz,he⟩ => s.injective he ▸ hz⟩

theorem fixed_iff [IsGalois ℚ K] (x y : K) :
    y ∈ adjoin ℚ ({x} : Set K) ↔ ∀ σ : K ≃ₐ[ℚ] K, σ x = x → σ y = y := by
  have fix (σ : K ≃ₐ[ℚ] K) (h : σ x = x) :
      ∀ z ∈ adjoin ℚ ({x} : Set K), σ z = z := by
    apply (IntermediateField.forall_mem_adjoin_smul_eq_self_iff ℚ σ).mpr
    simpa using h
  constructor
  · exact fun hy σ h => fix σ h y hy
  · intro H
    rw [← IsGalois.fixedField_fixingSubgroup (adjoin ℚ ({x} : Set K)),mem_fixedField_iff]
    intro σ h
    exact H σ ((mem_fixingSubgroup_iff _ _).mp h x (subset_adjoin _ _ (Set.mem_singleton _)))

namespace Data
variable (D : Data X A K)

theorem row_coeff (l : Fin k → ℚ) (c : ℕ) (j : Fin J) :
    D.f.incl (row K l (D.coefficient c j)) =
      (((∑ i, (l i : ℝ) * A j i) * X ^ ((j.val+1)*c) : ℝ) : ℂ) := by
  rw [coefficient,map_smul,smul_eq_mul,mul_comm,row_apply,pow_mul]
  simp [D.lift,D.base]

theorem space_iff (l : Fin k → ℚ) (h c : ℕ) :
    l ∈ space X A h c ↔
      ∀ j, ∀ σ : K ≃ₐ[ℚ] K, σ (D.x^h) = D.x^h →
        σ (row K l (D.coefficient c j)) = row K l (D.coefficient c j) := by
  let := D.f.galois
  rw [mem_space]
  refine forall_congr' fun j => ?_
  rw [← fixed_iff,transfer D.f.incl, D.row_coeff,map_pow,D.base]
  let r : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
  rw [transfer r]
  rw [map_pow]
  rfl

theorem grows_monomial (j : Fin J) (σ : K ≃ₐ[ℚ] K) :
    grows D.frame.incl (.inl σ) (D.monomial j) ↔ 1 < ‖D.f.incl (σ D.x)‖ := by
  change 1 < ‖D.f.incl (σ ((D.x ^ (j.val+1)) ^ D.f.M))‖ ↔ _
  simp only [map_pow,norm_pow]
  constructor
  · intro H
    by_contra! hl
    exact (pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) hl)).not_gt H
  · exact fun h => one_lt_pow₀ (one_lt_pow₀ h (Nat.succ_ne_zero _)) D.f.pos.ne'

theorem annihilates_iff (l : Fin k → ℚ) (c : ℕ) :
    D.frame.W c ≤ LinearMap.ker (row K l) ↔
      ∀ (j : Fin J) (v : Place K), grows D.frame.incl v (D.monomial j) →
        row K l (D.frame.coeff c v (D.monomial j)) = row K l (D.coefficient c j) := by
  rw [LocalFrame.W,Submodule.span_le]
  constructor
  · intro H j v hv
    have hg : grows D.frame.incl (.inl AlgEquiv.refl) (D.monomial j) :=
      (D.grows_monomial j _).mpr D.growth
    have he : D.frame.coeff c (.inl AlgEquiv.refl) (D.monomial j) = D.coefficient c j :=
      D.seed_eq c j
    have H' := H (show D.frame.coeff c v (D.monomial j) -
        D.frame.coeff c (.inl AlgEquiv.refl) (D.monomial j) ∈ _ from
      ⟨D.monomial j,v,.inl AlgEquiv.refl,hv,hg,rfl⟩)
    rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,sub_eq_zero,he] at H'
    exact H'
  · intro H
    have he {x : K} {v w : Place K} (hv : grows D.frame.incl v x)
        (hw : grows D.frame.incl w x) (hn : D.frame.coeff c v x ≠ 0) :
        row K l (D.frame.coeff c v x) = row K l (D.frame.coeff c w x) := by
      cases v with
      | inr _ => exact (hn rfl).elim
      | inl σ =>
        have hs : D.seed c (σ x) ≠ 0 := by
          intro h
          apply hn
          change σ.symm ∘ D.seed c (σ x) = _
          funext i; simp [h]
        obtain ⟨j,hj⟩ := D.in_support hs
        obtain ⟨w',hw',ew⟩ := D.frame.conjugate_chart c σ hw
        have hw'' := H j w' (hj ▸ hw')
        rw [← hj,ew,row_commutes] at hw''
        apply σ.injective
        change σ (row K l (σ.symm ∘ D.seed c (σ x))) = _
        rw [row_commutes,σ.apply_symm_apply,hj,D.seed_eq,hw'']
    rintro _ ⟨x,v,w,hv,hw,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,sub_eq_zero]
    by_cases h : D.frame.coeff c v x = 0
    · by_cases h' : D.frame.coeff c w x = 0
      · rw [h,h']
      · exact (he hw hv h').symm
    · exact he hv hw h

theorem grows_iff (hh : h = Rank.collapse D.f.incl D.x) (hp : 0 < h)
    (σ : K ≃ₐ[ℚ] K) :
    1 < ‖D.f.incl (σ D.x)‖ ↔ σ (D.x^h) = D.x^h := by
  constructor
  · exact fun hg => (Rank.collapse_dvd _ D.nonzero _).mp (hh ▸ dvd_refl _) σ hg
  · intro he
    have hg := one_lt_pow₀ D.growth hp.ne'
    rw [← norm_pow,← map_pow,← he,map_pow,map_pow,norm_pow] at hg
    exact lt_of_not_ge fun hle => (pow_le_one₀ (norm_nonneg _) hle).not_gt hg

theorem multiple (hh : h = Rank.collapse D.f.incl D.x) (hp : 0 < h) : h ∣ D.f.M := by
  subst h
  exact (dvd_mul_left _ _).trans (D.period hp)

theorem fixes_monomial (j : Fin J) (hh : h = Rank.collapse D.f.incl D.x) (hp : 0 < h)
    (σ : K ≃ₐ[ℚ] K) (hg : 1 < ‖D.f.incl (σ D.x)‖) :
    σ (D.monomial j) = D.monomial j := by
  rw [monomial,← pow_mul]
  exact (Rank.collapse_dvd _ D.nonzero _).mp
    (dvd_mul_of_dvd_right (hh ▸ D.multiple hh hp) _) σ hg

theorem finite_iff (hi : IsIntegral ℤ D.x) (hh : h = Rank.collapse D.f.incl D.x)
    (hp : 0 < h) (l : Fin k → ℚ) (c : ℕ) :
    D.frame.W c ≤ LinearMap.ker (row K l) ↔ l ∈ space X A h c := by
  rw [D.annihilates_iff,D.space_iff]
  have he (j : Fin J) (σ : K ≃ₐ[ℚ] K) (hg : 1 < ‖D.f.incl (σ D.x)‖) :
      row K l (D.frame.coeff c (.inl σ) (D.monomial j)) =
        σ.symm (row K l (D.coefficient c j)) := by
    change row K l (σ.symm ∘ D.seed c (σ (D.monomial j))) = _
    rw [D.fixes_monomial j hh hp σ hg,D.seed_eq,row_commutes]
  constructor
  · intro H j σ hs
    have hg := (D.grows_iff hh hp σ).mpr hs
    have ht := H j (.inl σ) ((D.grows_monomial j σ).mpr hg)
    rw [he j σ hg] at ht
    exact (congrArg σ ht.symm).trans (σ.apply_symm_apply _)
  · intro H j v hv
    cases v with
    | inr p =>
      have hint : IsIntegral ℤ (D.monomial j) := (hi.pow _).pow _
      exact False.elim ((p.valuation_le_one (K := K)
        (⟨D.monomial j,hint⟩ : NumberField.RingOfIntegers K)).not_gt hv)
    | inl σ =>
      have hg := (D.grows_monomial j σ).mp hv
      rw [he j σ hg]
      apply σ.injective
      rw [σ.apply_symm_apply,H j σ ((D.grows_iff hh hp σ).mp hg)]

theorem infinite_zero (h : ¬ ∃ n, Exceptional D.f.incl D.x n) (l : Fin k → ℚ)
    (c : ℕ) (hl : D.frame.W c ≤ LinearMap.ker (row K l)) :
    ∀ j, row K l (D.coefficient c j) = 0 := by
  rw [D.annihilates_iff] at hl
  intro j
  by_cases hi : IsIntegral ℤ D.x
  · have hc : ¬ 0 < Rank.collapse D.f.incl D.x :=
      fun hp => h ⟨_,(least_exceptional _ D.nonzero hi hp).1⟩
    rw [Rank.collapse_pos] at hc
    push Not at hc
    obtain ⟨σ,hg,hσ⟩ := hc
    have hs : D.seed c (σ (D.monomial j)) = 0 := by
      by_contra hn
      obtain ⟨i,he⟩ := D.in_support hn
      have e := D.orbit he
      subst i
      apply hσ
      refine isOfFinOrder_iff_pow_eq_one.mpr
        ⟨(j.val+1)*D.f.M,Nat.mul_pos (Nat.succ_pos _) D.f.pos,?_⟩
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ D.nonzero), ← map_pow,pow_mul]
      exact he
    rw [← hl j (.inl σ) ((D.grows_monomial j σ).mpr hg)]
    change row K l (σ.symm ∘ D.seed c (σ (D.monomial j))) = _
    rw [row_commutes,hs,map_zero,map_zero]
  · have hm : ¬ IsIntegral ℤ (D.monomial j) := fun hm =>
      hi (IsIntegral.of_pow (Nat.succ_pos _) (IsIntegral.of_pow D.f.pos hm))
    obtain ⟨p,hp⟩ := growing_finite hm
    rw [← hl j (.inr p) hp]
    exact map_zero _

theorem independent_iff (c : ℕ) :
    independent A ↔ ∀ l : Fin k → ℚ, (∀ j, row K l (D.coefficient c j) = 0) → ∀ i, l i = 0 := by
  rw [independent,Fintype.linearIndependent_iff]
  refine forall_congr' fun l => ?_
  have hp : 0 < X := zero_lt_one.trans D.large
  have he (j : Fin J) : row K l (D.coefficient c j) = 0 ↔ ∑ i, (l i : ℝ) * A j i = 0 := by
    rw [← map_eq_zero_iff D.f.incl D.f.incl.injective,D.row_coeff]
    rw [Complex.ofReal_eq_zero]
    simp [hp.ne']
  simp only [he,funext_iff,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,Rat.smul_def]

end Data

theorem rational_rows {d : ℕ} {π : (Fin k → K) →ₗ[K] (Fin d → K)}
    (hπ : Frame.RationalProjection π) :
    ∃ r : Fin d → Fin k → ℚ, ∀ v j, π v j = row K (r j) v := by
  choose b hb using hπ
  refine ⟨fun j i => b i j,fun v j => ?_⟩
  rw [Projection.expand, row_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [hb,mul_comm]
  simp

namespace Data
variable (D : Data X A K)

theorem infinite (h : ¬ ∃ n, Exceptional D.f.incl D.x n) (ha : independent A) (c : ℕ) :
    D.frame.W c = ⊤ := by
  obtain ⟨d,m,_,_,⟨Q⟩⟩ := LocalProjection.frame_coordinates D.frame c
  obtain ⟨r,hr⟩ := rational_rows Q.rational
  have h₀ : Q.π = 0 := by
    apply LinearMap.ext
    intro v
    funext j
    have hl : D.frame.W c ≤ LinearMap.ker (row K (r j)) := by
      intro z hz
      rw [LinearMap.mem_ker,← hr]
      rw [← Q.kernel,LinearMap.mem_ker] at hz
      rw [hz]
      rfl
    have ht := (D.independent_iff c).mp ha (r j) (D.infinite_zero h (r j) c hl)
    rw [hr,row_apply]
    simp [ht]
  rw [← Q.kernel,h₀,LinearMap.ker_zero]

theorem infinite_good (h : ¬ ∃ n, Exceptional D.f.incl D.x n) (ha : independent A) (c : ℕ) :
    D.frame.GoodAt c := by
  intro d π hπ _ hk N _
  have hzero : π = 0 := LinearMap.ker_eq_top.mp (hk.trans (D.infinite h ha c))
  have hempty : IsEmpty (Fin d) := by
    constructor
    intro i
    obtain ⟨x,hx⟩ := hπ (fun _ => 1)
    rw [hzero] at hx
    exact zero_ne_one (congrFun hx i : (0 : K) = 1)
  exact regularMap_empty _
end Data
end RPH.Coeff
