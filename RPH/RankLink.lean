module

public import RPH.Threshold

@[expose] public section


/-! Identify the number of basis characters of an actual frame with the
degree-based rank of the least exceptional power. -/
noncomputable section
open scoped Classical
open Finset Polynomial Multiplicative
namespace RPH.Frame
variable {K : Type} [Field K] [NumberField K] {k : ℕ} {ι : Type} [Fintype ι]

section General
variable {a : Fin k → ℝ} (f : Frame a K)

theorem value_pow (v : Fin f.s → ℤ) (n : ℕ) : f.value (n • v) = f.value v ^ n := by
  unfold value; rw [ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val]

theorem value_relations {v : ι → Fin f.s → ℤ} {y : ι → K} {q : ℕ}
    (hq : 0 < q) (hv : ∀ i, f.value (v i) = y i ^ q) (m : ι → ℤ) :
    ∑ i, m i • v i = 0 ↔ IsOfFinOrder (∏ i, y i ^ m i) := by
  have H : f.value (∑ i, m i • v i) = (∏ i, y i ^ m i) ^ q := by
    unfold value
    rw [ofAdd_sum, map_prod, show (↑(∏ i, f.g (ofAdd (m i • v i))) : K) = ∏ i, (f.g (ofAdd (m i • v i)) : K) from map_prod (Units.coeHom K) _ _, ← prod_pow]
    refine prod_congr rfl (fun i _ => ?_)
    rw [ofAdd_zsmul, map_zpow, Units.val_zpow_eq_zpow_val]
    change f.value (v i) ^ m i = _
    rw [hv i, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
  constructor
  · intro he
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨q,hq,?_⟩
    rw [← H, he]; simp [value]
  · intro h
    obtain ⟨n,hn,he⟩ := h.exists_pow_eq_one
    apply smul_right_injective _ hn.ne'
    apply f.value_injective
    rw [f.value_pow, H, ← pow_mul, mul_comm, pow_mul, he, one_pow]
    simp [value]

theorem span_frame (S : Submodule ℤ (Fin f.s → ℤ))
    (hs : ∀ (σ : K ≃ₐ[ℚ] K) i, ∃ u ∈ S, f.value u = σ (f.b i ^ f.M)) : ⊤ ≤ S := by
  intro x _
  have hx : f.g (ofAdd x) ∈ f.g.range := ⟨_,rfl⟩
  rw [f.generated] at hx
  have H : ∃ u ∈ S, f.g (ofAdd u) = f.g (ofAdd x) := by
    generalize f.g (ofAdd x) = z at hx ⊢
    induction hx using Subgroup.closure_induction with
    | mem z hz =>
      obtain ⟨σ,i,hi⟩ := hz
      obtain ⟨u,hu,he⟩ := hs σ i
      exact ⟨u,hu,Units.ext (he.trans hi.symm)⟩
    | one => exact ⟨0,S.zero_mem,by simp⟩
    | mul _ _ _ _ uh vh =>
      obtain ⟨u,hu,rfl⟩ := uh
      obtain ⟨v,hv,rfl⟩ := vh
      exact ⟨u+v,S.add_mem hu hv, by simp⟩
    | inv _ _ uh =>
      obtain ⟨u,hu,rfl⟩ := uh
      exact ⟨-u,S.neg_mem hu,by simp⟩
  obtain ⟨u,hu,he⟩ := H
  exact (ofAdd.injective (f.free he)) ▸ hu

theorem rank_basis {v : ι → Fin f.s → ℤ} (h : LinearIndependent ℤ v)
    (hs : ⊤ ≤ Submodule.span ℤ (Set.range v)) : f.s = Fintype.card ι := by
  simpa only [Module.finrank_pi, Fintype.card_fin] using
    Module.finrank_eq_card_basis (Module.Basis.mk h hs)

theorem rank_after_omitting {v : ι → Fin f.s → ℤ}
    (hs : ⊤ ≤ Submodule.span ℤ (Set.range v))
    (h : ∀ m : ι → ℤ, ∑ i, m i • v i = 0 ↔ ∃ c, ∀ i, m i = c) (β : ι) :
    f.s = Fintype.card ι - 1 := by
  let w := fun i : {i : ι // i ≠ β} => v i.val
  have hw : LinearIndependent ℤ w := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    let m := fun j => if hj : j ≠ β then g ⟨j,hj⟩ else 0
    have hm : ∑ j, m j • v j = 0 := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun j => j ≠ β)]
      have H : ∑ j : {j // j ≠ β}, m j.val • v j.val = ∑ j, g j • w j := by
        exact sum_congr rfl (fun j _ => by simp [m,j.property,w])
      rw [H, hg, zero_add]
      exact sum_eq_zero (fun j _ => by simp [m,j.property])
    obtain ⟨c,hc⟩ := (h m).mp hm
    have hc0 := hc β
    simp [m] at hc0
    simpa [m,i.property] using (hc i.val).trans hc0.symm
  have hsum : ∑ i, v i = 0 := by
    simpa using (h (fun _ => 1)).mpr ⟨1,fun _ => rfl⟩
  have hspan : ⊤ ≤ Submodule.span ℤ (Set.range w) := by
    refine hs.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨i,rfl⟩
    have hm (j) (hj : j ≠ β) : v j ∈ Submodule.span ℤ (Set.range w) :=
      Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩
    by_cases hi : i = β
    · subst i
      have hsum' := add_sum_erase univ v (mem_univ β)
      rw [hsum] at hsum'
      rw [eq_neg_of_add_eq_zero_left hsum']
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => hm j (mem_erase.mp hj).1)
    exact hm _ hi
  have he := f.rank_basis hw hspan
  rw [Fintype.card_subtype_compl (fun i => i = β), Fintype.card_subtype_eq] at he
  exact he
end General

variable {X : ℝ} (f : Frame (consecutive X k) K)

theorem root_span [IsGalois ℚ K] (hk : 0 < k) {x : K} (he : f.incl x = X)
    {h q : ℕ} (hm : f.M = h*q) (p : ℚ[X]) [Fact ((p.map (algebraMap ℚ K)).Splits)]
    (hp : Irreducible p) (β : p.rootSet K) (hβ : β.val = x^h) :
    ∃ w : p.rootSet K → Fin f.s → ℤ, (∀ i, f.value (w i) = i.val ^ q) ∧
      ⊤ ≤ Submodule.span ℤ (Set.range w) := by
  have h (i : p.rootSet K) : ∃ v, f.value v = i.val ^ q := by
    obtain ⟨σ,e,he',hh⟩ := Rank.send_root hp β i
    obtain ⟨v,_,hv⟩ := f.covers σ ⟨0,hk⟩
    change f.value v = _ at hv
    rw [f.bases x he, hm] at hv
    refine ⟨v,?_⟩
    rw [hv, ← he', hh, hβ, pow_mul]
    simp
  choose w hw using h
  refine ⟨w,hw,f.span_frame _ ?_⟩
  intro σ i
  let j : p.rootSet K := ⟨σ β.val, rootSet_mapsTo σ.toAlgHom β.property⟩
  refine ⟨(i.val+1) • w j, Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩),?_⟩
  rw [f.value_pow, hw, f.bases x he, hm]
  change (σ β.val ^ q) ^ (i.val+1) = σ ((x^(i.val+1))^(h*q))
  rw [hβ, ← map_pow, ← map_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← mul_assoc, mul_comm (h*q)]

theorem rank_salem {p : ℚ[X]} {q : ℕ} (hq : 0 < q) {w : p.rootSet K → Fin f.s → ℤ}
    (hw : ∀ i, f.value (w i) = i.val ^ q) (hs : ⊤ ≤ Submodule.span ℤ (Set.range w))
    {d : ℕ} (b : Fin d → p.rootSet K)
    (hb : ∀ i : p.rootSet K, ∃ j, i.val = (b j).val ∨ i.val = (b j).val⁻¹)
    (hr : ∀ n : Fin d → ℤ, IsOfFinOrder (∏ j, (b j).val ^ n j) → ∀ i, n i = 0) :
    f.s = d := by
  let v := w ∘ b
  have hv : LinearIndependent ℤ v := by
    apply Fintype.linearIndependent_iff.mpr
    exact fun m hm => hr _ ((f.value_relations (v := v) (y := fun i => (b i).val)
      hq (fun i => hw (b i)) m).mp hm)
  rw [← Fintype.card_fin d]
  refine f.rank_basis hv (hs.trans (Submodule.span_le.mpr ?_))
  rintro _ ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := hb i
  have hvj : w (b j) ∈ Submodule.span ℤ (Set.range v) := Submodule.subset_span ⟨j,rfl⟩
  rcases hj with hj | hj
  · rw [show i = b j from Subtype.ext hj]; exact hvj
  have hneg : w i = -w (b j) := by
    apply f.value_injective
    rw [hw,hj,inv_pow,← hw]
    simp [value]
  rw [hneg]
  exact Submodule.neg_mem _ hvj

theorem rank_link (hX : 1 < X) (hk : 0 < k) {x : K} (he : f.incl x = X)
    (hi : IsIntegral ℤ x) (hp : 0 < Rank.collapse f.incl x)
    (hM : Rank.collapse f.incl x ∣ f.M) :
    f.s = conjugateRank f.incl (x^Rank.collapse f.incl x) := by
  let := f.galois
  let h := Rank.collapse f.incl x
  obtain ⟨q,hq⟩ := hM
  have hq' : 0 < q := Nat.pos_of_dvd_of_pos (show q ∣ f.M from hq ▸ dvd_mul_left _ _) f.pos
  let p := minpoly ℚ (x^h)
  have hp' : Irreducible p :=
    minpoly.irreducible (Algebra.IsIntegral.isIntegral _)
  let : Fact ((p.map (algebraMap ℚ K)).Splits) := ⟨Normal.splits inferInstance _⟩
  let β : p.rootSet K := ⟨x^h, (mem_rootSet_of_ne hp'.ne_zero).mpr (minpoly.aeval _ _)⟩
  obtain ⟨w,hw,hs⟩ := f.root_span hk he hq p hp' β rfl
  have hβ : 1 < ‖f.incl β.val‖ := by
    change 1 < ‖f.incl (x^h)‖
    rw [map_pow, norm_pow, he, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact one_lt_pow₀ hX hp.ne'
  have hg := (least_exceptional f.incl (x := x)
    (by intro h0; simp [h0] at he; have : (0 : ℝ) = X := by exact_mod_cast he
        linarith) hi hp).1.2.2
  have hall (i : p.rootSet K) : ∃ σ : K ≃ₐ[ℚ] K, i.val = σ (x^h) := by
    obtain ⟨σ,e,he',hh⟩ := Rank.send_root hp' β i
    exact ⟨σ,by rw [← he',hh]⟩
  have hl (i : p.rootSet K) (hneq : i ≠ β) : ‖f.incl i.val‖ ≤ 1 := by
    obtain ⟨σ,hσ⟩ := hall i
    rw [hσ]
    exact hg σ (fun hi => hneq (Subtype.ext (hσ.trans hi)))
  unfold conjugateRank
  dsimp only
  split
  · rename_i hSalem
    obtain ⟨σ,hσ⟩ := hSalem
    let γ : p.rootSet K := ⟨σ β.val, rootSet_mapsTo σ.toAlgHom β.property⟩
    obtain ⟨_,b,hb,hr⟩ := Rank.salem_rank hp' f.incl β hβ hl γ hσ
    exact f.rank_salem hq' hw hs b hb hr
  rename_i hPisot
  have hl' (i : p.rootSet K) (hi : i ≠ β) : ‖f.incl i.val‖ < 1 := by
    refine (hl i hi).lt_of_ne ?_
    obtain ⟨σ,hσ⟩ := hall i
    exact fun h1 => hPisot ⟨σ,hσ ▸ h1⟩
  have H (m : p.rootSet K → ℤ) := (f.value_relations hq' hw m).trans
    (Rank.pisot_relations hp' f.incl.toRingHom β hβ (hi.pow h) hl' m)
  have hd : Fintype.card (p.rootSet K) = p.natDegree :=
    card_rootSet_eq_natDegree hp'.separable Fact.out
  change f.s = if IsIntegral ℤ β.val⁻¹ then p.natDegree-1 else p.natDegree
  split
  · rename_i hu
    rw [← hd]
    exact f.rank_after_omitting hs (by simpa only [hu,ite_true] using H) β
  · rename_i hu
    rw [← hd]
    refine f.rank_basis (Fintype.linearIndependent_iff.mpr (fun m hm => ?_)) hs
    simpa only [hu,ite_false] using (H m).mp hm

/-- The arithmetic rank input to the threshold is now discharged. -/
theorem threshold_rank (hX : 1 < X) (hk : 0 < k) {x : K} (he : f.incl x = X)
    (hcase : IsIntegral ℤ x → 0 < Rank.collapse f.incl x →
      Rank.collapse f.incl x ∣ f.M ∧ f.SmallFibres (Rank.collapse f.incl x) f.s) :
    BelowThreshold f.incl x k ↔ f.Good := by
  apply f.threshold_geometry hX hk he
  intro hi hp
  obtain ⟨hM,hsmall⟩ := hcase hi hp
  exact ⟨hM,f.rank_link hX hk he hi hp hM,hsmall⟩

end RPH.Frame
