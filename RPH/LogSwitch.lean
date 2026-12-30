module

public import RPH.LogAgreement

@[expose] public section


/-! Keep one fixed transcendence basis on the base and switch chart
only where required. The square of each local infinity equation clears
the corresponding double pole. -/
noncomputable section
open Module
namespace RPH.LogForm
variable {K E Ω C ι : Type} [Field K] [Field E] [Field Ω] [CommRing C]
    [Algebra K E] [Algebra E Ω] [Algebra K Ω] (g : C →+* Ω)

omit [Algebra K E] in
theorem switch_one (u : E)
    (h : algebraMap E Ω u ∈ g.range ∨ ∃ t : C, g t * algebraMap E Ω u = 1) :
    ∃ (v : E) (x d : C) (r : Ω),
      (v = u ∨ v = u⁻¹) ∧ g x = algebraMap E Ω v ∧
      Infinity g.range (algebraMap E Ω u) (g d) ∧
      r ≠ 0 ∧ g d ≠ 0 ∧ r * g d ^ 2 ∈ g.range ∧
      ∀ δ : Derivation K Ω Ω, r * δ (algebraMap E Ω v) = δ (algebraMap E Ω u) := by
  rcases h with ⟨x,hx⟩|⟨t,ht⟩
  · refine ⟨u,x,1,1,Or.inl rfl,hx,Or.inl ⟨map_one _,⟨_,hx⟩⟩,one_ne_zero,
      by simp,by simp,fun δ => one_mul _⟩
  have hn := right_ne_zero_of_mul_eq_one ht
  refine ⟨u⁻¹,t,t,-((algebraMap E Ω u)^2),Or.inr rfl,?_,Or.inr ⟨ht,⟨_,rfl⟩⟩,
    neg_ne_zero.mpr (pow_ne_zero _ hn),left_ne_zero_of_mul_eq_one ht,?_,?_⟩
  · rw [map_inv₀]
    exact (inv_eq_of_mul_eq_one_left ht).symm
  · rw [neg_mul,← mul_pow,mul_comm _ (g t),ht,one_pow]
    exact g.range.neg_mem g.range.one_mem
  intro δ
  rw [map_inv₀]
  exact reciprocal_derivative δ _ hn

variable [Fintype ι] [DecidableEq ι] {s l : ℕ}

theorem switch_parameters (u : ι → E) (hu : IsTranscendenceBasis K u)
    (h : ∀ i, algebraMap E Ω (u i) ∈ g.range ∨ ∃ t : C, g t * algebraMap E Ω (u i) = 1) :
    ∃ (v : ι → E) (x d : ι → C) (r : Ω),
      IsTranscendenceBasis K v ∧ g ∘ x = algebraMap E Ω ∘ v ∧
      (∀ i, Infinity g.range (algebraMap E Ω (u i)) (g (d i))) ∧
      r ≠ 0 ∧ (∏ i, d i ^ 2) ≠ 0 ∧ r * g (∏ i, d i ^ 2) ∈ g.range ∧
      ∀ (b : Basis (Slots ι s l) Ω (KaehlerDifferential K Ω)) (t : Fin s → Ω) (Z : Fin l → Ω),
        r * volume b (algebraMap E Ω ∘ v) t Z = volume b (algebraMap E Ω ∘ u) t Z := by
  choose v x d r hv hx hd hr hn hc hδ using fun i => switch_one (K := K) g (u i) (h i)
  refine ⟨v,x,d,∏ i, r i,inverse_basis u hu hv,funext hx,hd,
    Finset.prod_ne_zero_iff.mpr (fun i _ => hr i),?_,?_,?_⟩
  · intro he
    have h' := congrArg g he
    simp only [map_prod,map_pow,map_zero] at h'
    exact (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero 2 (hn i))) h'
  · simp only [map_prod,map_pow,← Finset.prod_mul_distrib]
    exact g.range.prod_mem fun i _ => hc i
  · intro b t Z
    exact corrected_matrix (dualDeriv b) _ _ r t Z (fun i j => hδ i _)

end RPH.LogForm
