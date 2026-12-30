module

public import RPH.BoxCharge

@[expose] public section


/-! The moving lower bound on the common image implies the precise normalized
cost inequality, with a separate cost for the final block. -/
noncomputable section
open RPH.Laurent Module Filter
open scoped Classical Topology
namespace RPH.Box
variable {ν E : Type} [Field E] [Fintype ν]

theorem nonnegative_sum {V I : Type} [AddCommGroup V] [Module E V] [Fintype I]
    (b : Basis I E V) {J : ν → Type} [∀ v, Fintype (J v)]
    (d : ∀ v, Basis (J v) E V) (g : ν → V → ℕ → ℝ)
    (w : ∀ v, J v → ℝ) (hl : MovingLower E g I)
    (hu : ∀ v j, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, g v (d v j) n ≤ w v j + ε) :
    0 ≤ ∑ v, ∑ j, w v j := by
  let e (v) : I ≃ J v := Fintype.equivOfCardEq
    ((finrank_eq_card_basis b).symm.trans (finrank_eq_card_basis (d v)))
  let r (v) (i) := d v (e v i)
  have hi (v) : LinearIndependent E (r v) :=
    (d v).linearIndependent.comp _ (e v).injective
  let T := ∑ v, ∑ j, w v j
  let M : ℝ := (Fintype.card ν : ℝ) * (Fintype.card I : ℝ)
  by_contra! hn
  have hM : 0 ≤ M := by unfold M; positivity
  let ε := -T/(M+2)
  have he : 0 < ε := div_pos (neg_pos.mpr hn) (by positivity)
  have hupper : ∀ᶠ n in atTop, ∀ v i, g v (r v i) n ≤ w v (e v i) + ε :=
    eventually_all.mpr fun v => eventually_all.mpr fun i => hu v (e v i) ε he
  obtain ⟨n,h₁,h₂⟩ := ((hl r hi ε he).and hupper).exists
  have h := h₁.trans (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun i _ => h₂ v i)
  have ht (v) : (∑ i, w v (e v i)) = ∑ j, w v j := (e v).sum_comp (w v)
  simp only [Finset.sum_add_distrib, ht, Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← mul_assoc] at h
  change -ε ≤ T + M * ε at h
  have hh : ε*(M+2) = -T := div_mul_cancel₀ _ (by positivity)
  linarith

namespace Data
variable {s l L : ℕ} {J Ω : Type} [Fintype J] [Field Ω]
  [Algebra (FractionRing (RingOf E s l)) Ω] [Algebra E Ω]
  [IsScalarTower E (FractionRing (RingOf E s l)) Ω] {D : Data s l E J Ω}

theorem charge_bound (C : ν → D.Chart L) (O : D.Chart L) (B : ℕ)
    (hp : ∀ x, ∑ v, (C v).w x = 0) (r t : ν → ℝ) (w : ℝ)
    (hw : ∑ v, (C v).w (C v).μ = D.a * w)
    (g : ν → LinearMap.range (D.projection L B) → ℕ → ℝ)
    (hl : MovingLower E g (O.Index B))
    (hu : ∀ v j, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      g v ((C v).imageBasis B j) n ≤ (C v).charge B (r v) (t v) j + ε) :
    0 ≤ (Fintype.card J : ℝ) * (region s l L B).card * (∑ v, r v) -
      (D.middle L B).card * (D.a * w) +
      ((region s l L B).card - (D.middle L B).card : ℝ) * (∑ v, t v) := by
  rw [← hw,← all_costs C B hp]
  exact nonnegative_sum (O.imageBasis B) (fun v => (C v).imageBasis B) g _ hl hu

theorem normalize_cost {k d u a w R T : ℝ} (hd : 0 < d)
    (h : 0 ≤ k*d*R - u*(a*w) + (d-u)*T) :
    0 ≤ k*R - u/d*a*w + (1-u/d)*T := by
  apply nonneg_of_mul_nonneg_left _ hd
  convert h using 1
  field_simp

theorem cost_limit (C : ν → D.Chart L) (O : D.Chart L)
    (hp : ∀ x, ∑ v, (C v).w x = 0) (r t : ν → ℝ) (w : ℝ)
    (hw : ∑ v, (C v).w (C v).μ = D.a * w)
    (g : ∀ B, ν → LinearMap.range (D.projection L B) → ℕ → ℝ)
    (hl : ∀ B, MovingLower E (g B) (O.Index B))
    (hu : ∀ B v j, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      g B v ((C v).imageBasis B j) n ≤ (C v).charge B (r v) (t v) j + ε) :
    D.a * w ≤ (Fintype.card J : ℝ) * (∑ v, r v) := by
  apply width_limit _ (∑ v, t v) _ _ _ (D.middle_ratio O.hs O.hL)
  filter_upwards with B
  have hpos : 0 < (region s l L B).card :=
    Finset.card_pos.mpr ⟨0,(region_eq O.hL O.hs _).mpr (by simp)⟩
  exact normalize_cost (by exact_mod_cast hpos) (charge_bound C O B hp r t w hw (g B)
    (hl B) (hu B))

end Data
end RPH.Box
