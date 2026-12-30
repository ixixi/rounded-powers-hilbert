module

public import RPH.LogFactors

@[expose] public section


/-! A hypersurface whose support is contained in a union of coordinate
hyperplanes has a reduced equation given by a subproduct. -/
noncomputable section
open OAI.NumberTheory.Vojta RPH.LogForm
open scoped Classical
namespace RPH.SimplePrime
variable {R I : Type} [CommRing R] [IsDomain R]

theorem radical_subproduct [DecompositionMonoid R] [Fintype I] (u : I → R)
    (hp : ∀ i, Prime (u i)) (g : R) (hg : ∏ i, u i ∈ (Ideal.span {g}).radical) :
    ∃ s : Finset I, (Ideal.span {g}).radical = Ideal.span {∏ i ∈ s, u i} := by
  let A := (Ideal.span {g}).radical
  let S := Finset.univ.filter (fun s : Finset I => (∏ i ∈ s, u i) ∈ A)
  have hm (s) : s ∈ S ↔ (∏ i ∈ s, u i) ∈ A := by simp [S]
  obtain ⟨s,hs,hmin⟩ := S.exists_min_image Finset.card ⟨_,(hm _).mpr hg⟩
  have hs' := (hm s).mp hs
  obtain ⟨n,hn⟩ := (hm s).mp hs
  have hd := Ideal.mem_span_singleton.mp hn
  have her (i) (hi : i ∈ s) : (∏ j ∈ s.erase i, u j) ∉ A :=
    fun h => (Finset.card_lt_card (Finset.erase_ssubset hi)).not_ge
      (hmin _ ((hm _).mpr h))
  have hdiv (i) (hi : i ∈ s) : u i ∣ g := by
    by_contra he
    have h := (hp i).irreducible.isRelPrime_iff_not_dvd.mpr he
    rw [← s.mul_prod_erase u hi,mul_pow] at hd
    exact her i hi ⟨n,Ideal.mem_span_singleton.mpr (h.symm.pow_right.dvd_of_dvd_mul_left hd)⟩
  have hpair (i) (hi : i ∈ s) : ¬ u i ∣ ∏ j ∈ s.erase i, u j := by
    intro h
    apply her i hi
    refine ⟨2*n,Ideal.mem_span_singleton.mpr (hd.trans ?_)⟩
    rw [pow_mul,← s.mul_prod_erase u hi]
    exact pow_dvd_pow_of_dvd (by rw [sq]; exact mul_dvd_mul h dvd_rfl) n
  refine ⟨s,le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hs')⟩
  intro r hr
  obtain ⟨m,hm'⟩ := hr
  have hx (i) (hi : i ∈ s) : u i ∣ r :=
    (hp i).dvd_of_dvd_pow ((hdiv i hi).trans (Ideal.mem_span_singleton.mp hm'))
  suffices ∀ t : Finset I, t ⊆ s → ∏ j ∈ t, u j ∣ r from
    Ideal.mem_span_singleton.mpr (this s Finset.Subset.rfl)
  intro t ht
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hnot ih =>
    obtain ⟨hi,ht'⟩ := Finset.insert_subset_iff.mp ht
    have hsub : t ⊆ s.erase i := Finset.subset_erase.mpr ⟨ht',hnot⟩
    have h : ¬ u i ∣ ∏ j ∈ t, u j :=
      fun hx => hpair i hi (hx.trans (Finset.prod_dvd_prod_of_subset t _ _ hsub))
    rw [Finset.prod_insert hnot]
    exact ((hp i).irreducible.isRelPrime_iff_not_dvd.mpr h).mul_dvd (hx i hi) (ih ht')

theorem crossing_sub [IsLocalRing R] [IsNoetherianRing R]
    (hreg : RegularFactorial) {A : Ideal R} (ha : Crossing A) (g : R)
    (hg : A ≤ (Ideal.span {g}).radical) : Crossing (Ideal.span {g}).radical := by
  obtain ⟨ι,hι,z,hz,hm,hd,n,j,hj,rfl⟩ := ha
  have := regular_of_parameters z hm hd
  have := hreg R
  obtain ⟨s,hs⟩ := radical_subproduct (z ∘ j) (fun i => prime_parameter z hm hd hreg (j i))
    g ((Ideal.span_singleton_le_iff_mem _).mp hg)
  let e := (Fintype.equivFin s).symm
  refine ⟨ι,hι,z,hz,hm,hd,_,fun i => j (e i).val,
    hj.comp (Subtype.val_injective.comp e.injective),?_⟩
  rw [hs,← s.prod_attach (z ∘ j)]
  have he := Fintype.prod_equiv e (fun i => z (j (e i).val)) (fun i => z (j i.val)) (fun _ => rfl)
  rw [he]
  rfl

end RPH.SimplePrime
