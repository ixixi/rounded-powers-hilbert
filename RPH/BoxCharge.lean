module

public import RPH.BoxDelete

@[expose] public section


/-! The weight and the cost of all retained rows. The original basis is
taken from unshifted monomials, before the local bases are compared. -/
noncomputable section
open RPH.Laurent Module Filter
open scoped Classical Topology
namespace RPH.Box.Data
variable {s l L B : ℕ} {E J Ω ν : Type} [Field E] [Fintype J] [Field Ω]
  [Algebra (FractionRing (RingOf E s l)) Ω]
  {D : Data s l E J Ω} [Fintype ν]
local notation "R₀" => RingOf E s l

theorem original (D : Data s l E J Ω) (hs : 0 < s) (hL : 0 < L) :
    ∃ C : D.Chart L, C.τ = AlgEquiv.refl := by
  obtain ⟨μ,hμ⟩ := exists_lead (0 : Exponent s l →+ ℝ) (pow_ne_zero D.a D.prime.ne_zero)
  exact ⟨⟨hs,hL,AlgEquiv.refl,fun _ _ _ => Iff.rfl,0,μ,hμ⟩,rfl⟩

namespace Chart
variable (C : D.Chart L)

theorem inhabited (B : ℕ) : Nonempty (C.Index B) := by
  obtain ⟨j,_⟩ := D.indiv
  exact ⟨⟨some j,⟨0,(region_eq C.hL C.hs _).mpr fun i => by simp⟩⟩⟩

def charge (B : ℕ) (r t : ℝ) (i : C.Index B) : ℝ :=
  C.w i.2.val + i.1.elim t (fun _ => r)

theorem charge_total (B : ℕ) (r t : ℝ) :
    (∑ i, C.charge B r t i) =
      (Fintype.card J : ℝ) * ((∑ x ∈ region s l L B, C.w x) + (region s l L B).card * r)
      + (∑ x ∈ C.retained B none, C.w x)
      + ((region s l L B).card - (D.middle L B).card : ℝ) * t := by
  have h (i : Option J) : (∑ x : ↥(C.retained B i), C.charge B r t ⟨i,x⟩) =
      (∑ x ∈ C.retained B i, C.w x) + (C.retained B i).card * i.elim t (fun _ => r) := by
    change (∑ x : ↥(C.retained B i), (C.w x.val + i.elim t (fun _ => r))) = _
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,
      ← Finset.sum_attach (C.retained B i) (fun x => C.w x)]
    rfl
  rw [Fintype.sum_sigma,Fintype.sum_option,h,C.retained_card,
    Nat.cast_sub (show (D.middle L B).card ≤ (region s l L B).card from
      fit_card _ C.hs C.hL C.leading_bound B)]
  simp_rw [h]
  simp only [retained,Option.elim_some,Option.elim_none,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  ring

end Chart

set_option maxHeartbeats 700000 in
theorem all_costs (C : ν → D.Chart L) (B : ℕ)
    (hp : ∀ x, ∑ v, (C v).w x = 0) (r t : ν → ℝ) :
    (∑ v, ∑ i, (C v).charge B (r v) (t v) i) =
      (Fintype.card J : ℝ) * (region s l L B).card * (∑ v, r v) -
      (D.middle L B).card * (∑ v, (C v).w (C v).μ) +
      ((region s l L B).card - (D.middle L B).card : ℝ) * (∑ v, t v) := by
  have htotal : (∑ v, ∑ x ∈ region s l L B, (C v).w x) = 0 := by
    rw [Finset.sum_comm]; simp [hp]
  have hlast : (∑ v, ∑ x ∈ (C v).retained B none, (C v).w x) =
      -((D.middle L B).card : ℝ) * ∑ v, (C v).w (C v).μ := by
    have ho (v : ν) : (∑ x ∈ (C v).omitted B, (C v).w x) =
        (∑ x ∈ D.middle L B, (C v).w x) + (D.middle L B).card * (C v).w (C v).μ := by
      rw [Chart.omitted,Finset.sum_image (add_left_injective _).injOn]
      simp [map_add, Finset.sum_add_distrib]
    have hzero : (∑ v, ∑ x ∈ D.middle L B, (C v).w x) = 0 := by
      rw [Finset.sum_comm];simp [hp]
    have h : (∑ v, ((∑ x ∈ (C v).retained B none, (C v).w x) +
        ∑ x ∈ (C v).omitted B, (C v).w x)) = 0 := by
      refine Eq.trans ?_ htotal
      exact Finset.sum_congr rfl fun v _ => Finset.sum_sdiff ((C v).omitted_subset B)
    simp_rw [ho] at h
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hzero,zero_add,← Finset.mul_sum] at h
    rw [neg_mul,eq_neg_iff_add_eq_zero]
    exact h
  simp_rw [Chart.charge_total]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
    htotal,hlast,← Finset.mul_sum,← Finset.mul_sum]
  ring

end RPH.Box.Data
