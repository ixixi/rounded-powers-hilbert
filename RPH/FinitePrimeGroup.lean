module

public import RPH.FinitePrimeResidue

@[expose] public section


/-! The prime table and Frobenius reduction give the full group
on all five roots at each of the ten thousand indicated times. -/
open Polynomial NumberField Equiv RPH.FinitePrimeKernel RPH.FinitePrimePolynomial
open RPH.FinitePrimeTests RPH.FinitePrimeTable RPH.FinitePrimeFactors RPH.FinitePrimeResidue
noncomputable section
namespace RPH.FinitePrimeGroup

variable {α : Type} [DecidableEq α] [Fintype α] {τ : Perm α}
theorem cycle_sum (hc : Fintype.card α = 5) (h : ∀ x, τ x ≠ x) :
    τ.cycleType.sum = 5 := by
  have hu : τ.support = Finset.univ := Finset.eq_univ_of_forall (fun x => Perm.mem_support.mpr (h x))
  rw [Perm.sum_cycleType,hu,Finset.card_univ,hc]

theorem cycle_five (hc : Fintype.card α = 5) (h : ∀ x, τ x ≠ x) (he : τ^5 = 1) :
    τ.cycleType = {5} := by
  have hsum := cycle_sum hc h
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have e := Perm.cycleType_of_pow_prime_eq_one he
  rw [e,Multiset.sum_replicate,nsmul_eq_mul,Nat.cast_id] at hsum
  rw [e,show τ.cycleType.card = 1 by omega]
  simp

theorem cycle_six (hc : Fintype.card α = 5) (h : ∀ x, τ x ≠ x) (he : τ^6 = 1) :
    τ.cycleType = {2,3} := by
  have hsum := cycle_sum hc h
  have hle := Multiset.card_nsmul_le_sum (show ∀ i ∈ τ.cycleType, 2 ≤ i from fun _ hm => Perm.two_le_of_mem_cycleType hm)
  rw [nsmul_eq_mul,Nat.cast_id] at hle
  have hpos : τ.cycleType.card ≠ 0 := by
    intro hz
    simp [Multiset.card_eq_zero.mp hz] at hsum
  have hne : τ.cycleType.card ≠ 1 := by
    intro h1
    obtain ⟨n,hn⟩ := Multiset.card_eq_one.mp h1
    rw [hn,Multiset.sum_singleton] at hsum
    have hdiv : n ∣ 6 := (Perm.dvd_of_mem_cycleType
      (show n ∈ τ.cycleType by simp [hn])).trans (orderOf_dvd_of_pow_eq_one he)
    rw [hsum] at hdiv
    exact (by decide : ¬5 ∣ 6) hdiv
  obtain ⟨i,j,e⟩ := Multiset.card_eq_two.mp (show τ.cycleType.card = 2 by omega)
  have hi := Perm.two_le_of_mem_cycleType (show i ∈ τ.cycleType by simp [e])
  have hj := Perm.two_le_of_mem_cycleType (show j ∈ τ.cycleType by simp [e])
  rw [e] at hsum ⊢
  change (i ::ₘ j ::ₘ (0:Multiset ℕ)).sum = 5 at hsum
  simp only [Multiset.sum_cons,Multiset.sum_zero] at hsum
  rcases show (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) by omega with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact Multiset.pair_comm _ _

theorem model {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {v : V}
    (hs : (poly ℚ v).Separable) (ht : ((poly ℚ v).map (algebraMap ℚ K)).Splits)
    {p q : ℕ} [Fact (Nat.Prime p)] [Fact (Nat.Prime q)]
    (hp : p < 300) (hq : q < 300) (wp : witness v p 5 = true) (wq : witness v q 6 = true) :
    Groups.Full (poly ℚ v) := by
  classical
  have hc : Fintype.card (Roots K v) = 5 :=
    (card_rootSet_eq_natDegree hs ht).trans (poly_degree ℚ v)
  obtain ⟨σ,hσ,h5⟩ := residue_permutation hs ht hp wp (by decide)
  obtain ⟨τ,hτ,h6⟩ := residue_permutation hs ht hq wq (by decide)
  let ρ := MulAction.toPermHom Gal(K/ℚ) (Roots K v)
  have htop : ρ.range = ⊤ := Groups.quintic_cycle_test hc ρ.range
    (s := ρ σ) (t := ρ τ) ⟨σ,rfl⟩ ⟨τ,rfl⟩
    (cycle_five hc hσ h5) (cycle_six hc hτ h6)
  have he : (poly ℚ v).map (algebraMap ℚ K) = ∏ x : Roots K v, (X-C x.val) := by
    rw [poly_map,factors hs ht]
  refine (Groups.full_of_root_model _ K (fun x : Roots K v => x.val)
    Subtype.val_injective he ?_).2.2
  intro π
  obtain ⟨g,rfl⟩ := show π ∈ ρ.range from htop.symm ▸ Subgroup.mem_top π
  exact ⟨g,fun _ => rfl⟩

theorem all_rows {m : ℕ} (hl : 1 ≤ m) (hu : m ≤ 10000) :
    Groups.SymmetricGroup (fun i : Fin 5 => ⌊((3:ℝ)/2)^((i.val+1)*m)⌋) ∧
    Irreducible (poly ℚ (coeffs m)) := by
  obtain ⟨p,q,hp,hq,_⟩ := certificates hl hu
  obtain ⟨pp,wp,fp,_⟩ := first hp
  obtain ⟨pq,wq,fq,_⟩ := first hq
  let : Fact p.Prime := ⟨pp⟩
  let : Fact q.Prime := ⟨pq⟩
  have hi := rational_irr ((five _ fp).mp wp)
  let K := (poly ℚ (coeffs m)).SplittingField
  let : NumberField K := NumberField.of_module_finite ℚ K
  have hs := hi.separable
  have : IsGalois ℚ K := IsGalois.of_separable_splitting_field hs
  rw [Groups.SymmetricGroup,← rational]
  exact ⟨⟨poly_degree _ _,hs,model (K := K) hs (SplittingField.splits _) fp fq wp wq⟩,hi⟩

end RPH.FinitePrimeGroup
