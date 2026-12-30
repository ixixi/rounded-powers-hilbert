module

public import RPH.StandardSums
public import RPH.IrreducibleRoots

@[expose] public section


/-! Connect the three standard coefficient maps to the threshold. -/
noncomputable section
open scoped Classical
open Polynomial Finset
namespace RPH.LatticeCases
open Survivors SmallPower StandardSums

variable {K : Type} [Field K] {s k : ℕ}

def Tests : Prop :=
  ∀ s d N : ℕ, 0 < d → d < s → 0 < N →
    FreeTest s d N ∧ ProductTest s d N ∧ PairTest s d N

theorem inverse {ι : Type} [Fintype ι] (x : ι → K) (hx : ∀ i, x i ≠ 0)
    (v : ι → Fin s → ℤ) (hv : Lattice x v) {i j : ι} (he : x i = (x j)⁻¹) :
    v i = -v j := by
  let m : ι → ℤ := Pi.single i 1 + Pi.single j 1
  have hp : ∏ a, x a ^ m a = 1 := by
    simp only [m,Pi.add_apply,zpow_add₀ (hx _),prod_mul_distrib]
    have H (b : ι) : ∏ a, x a ^ (Pi.single b 1 : ι → ℤ) a = x b := by
      rw [prod_eq_single b]
      · simp
      · intro a _ ha
        simp [Pi.single_eq_of_ne ha]
      · simp
    rw [H,H,he,inv_mul_cancel₀ (hx _)]
  have H (b : ι) : ∑ a, (Pi.single b 1 : ι → ℤ) a • v a = v b := by
    rw [sum_eq_single b]
    · simp
    · intro a _ ha
      simp [Pi.single_eq_of_ne ha]
    · simp
  have h := (hv.2 m).mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨1,by decide,by simpa using hp⟩)
  simp only [m,Pi.add_apply,add_smul,Finset.sum_add_distrib,H] at h
  exact eq_neg_of_add_eq_zero_left h

theorem standard [NumberField K] [IsGalois ℚ K] (R : Tests) (ι : K →ₐ[ℚ] ℂ) {x : K}
    (hx : 1 < ‖ι x‖) (hi : IsIntegral ℤ x)
    (hh : ∀ σ : K ≃ₐ[ℚ] K, σ x ≠ x → ‖ι (σ x)‖ ≤ 1) :
    PowerRegular ι x := by
  intro s hs d hd hds w hw r u N hu hN
  let p := minpoly ℚ x
  have hp : Irreducible p := minpoly.irreducible (Algebra.IsIntegral.isIntegral _)
  let : Fact ((p.map (algebraMap ℚ K)).Splits) := ⟨Normal.splits inferInstance _⟩
  let β : p.rootSet K := ⟨x,(mem_rootSet_of_ne hp.ne_zero).mpr (minpoly.aeval _ _)⟩
  have h₀ : β.val ≠ 0 := by
    change x ≠ 0
    intro h
    simp [h] at hx
    linarith
  have hn := Rank.nonzero_roots hp h₀
  have hc : Fintype.card (p.rootSet K) = p.natDegree :=
    card_rootSet_eq_natDegree hp.separable Fact.out
  have hsmall (i : p.rootSet K) (h : i ≠ β) : ‖ι i.val‖ ≤ 1 := by
    obtain ⟨σ,e,he,he'⟩ := Rank.send_root hp β i
    have hσ : i.val = σ x := by rw [← he,he']
    rw [hσ]
    exact hh σ (fun h' => h (Subtype.ext (hσ.trans h')))
  let b := fun i : p.rootSet K => ι (i.val ^ r)
  have hb (i : p.rootSet K) : b i ≠ 0 :=
    (map_ne_zero_iff _ ι.injective).mpr (pow_ne_zero _ (hn i))
  have hr := R s d (N*u) hd hds (Nat.mul_pos hN hu)
  unfold conjugateRank at hs
  dsimp only at hs
  split at hs
  · rename_i hS
    obtain ⟨σ,hσ⟩ := hS
    let γ : p.rootSet K := ⟨σ x,rootSet_mapsTo σ.toAlgHom β.property⟩
    obtain ⟨he,q,hq,_⟩ := Rank.salem_rank hp ι β hx hsmall γ hσ
    let a (j : Fin s) := q (Fin.cast hs j)
    let z (j : Fin s) : p.rootSet K :=
      ⟨(a j).val⁻¹,Rank.reciprocal_roots hp ι γ hσ (a j)⟩
    let g : Fin s ⊕ Fin s → p.rootSet K := Sum.elim a z
    have hg : Function.Surjective g := by
      intro i
      obtain ⟨j,hj⟩ := hq i
      let t : Fin s := Fin.cast hs.symm j
      have ht : a t = q j := by simp [a,t]
      rcases hj with hj|hj
      · exact ⟨.inl t, ht.trans (Subtype.ext hj.symm)⟩
      · refine ⟨.inr t, Subtype.ext ?_⟩
        change (a t).val⁻¹ = i.val
        rw [ht,hj]
    have hcard : Fintype.card (p.rootSet K) = Fintype.card (Fin s ⊕ Fin s) := by
      rw [hc,Fintype.card_sum,Fintype.card_fin,hs,← two_mul]
      exact he
    let e := Equiv.ofBijective g (hg.bijective_of_nat_card_le (by simpa [Nat.card_eq_fintype_card] using hcard.ge))
    apply pair_case w b hb hw.1 e _ _ hu hN hr.2.2
    · exact fun i => inverse _ hn w hw (i := z i) (j := a i) rfl
    · intro i
      change ι ((a i).val⁻¹ ^ r) = (ι ((a i).val ^ r))⁻¹
      rw [inv_pow,map_inv₀]
  · split at hs
    · rename_i hunit
      have hprod : (∏ i : p.rootSet K, i.val) ^ 2 = 1 :=
        (Rank.product_unit_iff hp h₀ hi).mpr hunit
      have ht : IsOfFinOrder (∏ i : p.rootSet K, i.val) :=
        isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,hprod⟩
      have hz : ∑ i, w i = 0 := by
        simpa using (hw.2 (fun _ => 1)).mpr (by simpa using ht)
      have hcard : Fintype.card (p.rootSet K) = s+1 := by
        rw [hc,hs,Nat.sub_add_cancel hp.natDegree_pos]
      exact product_case w b hb hw.1 hcard hz hu hN hr.2.1
    · exact free_case w b hb hw.1 (hc.trans hs.symm) hu hN hr.1

theorem threshold (R : Tests) {X : ℝ} (hX : 1 < X) (ha : IsAlgebraic ℚ X) (hk : 0 < k) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (f : Frame (consecutive X k) L)
      (x : L), f.incl x = X ∧
      (0 < Rank.collapse f.incl x → 2 * Rank.collapse f.incl x ∣ f.M) ∧
      ((f.Good → IrreducibleRoots (consecutive X k)) →
        ∀ z, BoundedRounding (consecutive X k) z →
          (BelowThreshold f.incl x k ↔ PolyUH ℚ z) ∧
          (PolyUH ℚ z ↔ Uniform (consecutive X k)) ∧
          (Uniform (consecutive X k) → AllPolyUH z)) := by
  obtain ⟨L,_,_,f,x,he,hd,h⟩ := Frame.threshold_by_irreducible hX ha hk
  let := f.galois
  refine ⟨L,inferInstance,inferInstance,f,x,he,hd,h (fun hi hp => ?_)⟩
  have hx : 1 < ‖f.incl x‖ := by
    rw [he, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact hX
  have hn : x ≠ 0 := by
    intro h₀
    simp [h₀] at hx
    linarith
  apply standard R _ _ (hi.pow _) (least_exceptional _ hn hi hp).1.2.2
  rw [map_pow,norm_pow]
  exact one_lt_pow₀ hx hp.ne'

end RPH.LatticeCases
