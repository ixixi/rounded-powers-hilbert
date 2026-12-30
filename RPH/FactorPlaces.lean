module

import all Mathlib.NumberTheory.Height.Basic
public import RPH.FactorLocal

@[expose] public section


/-! Gauss's lemma at all finite places and the compactness bound at
the unique infinite place of the rationals. -/
noncomputable section
open Polynomial Height NumberField Height.AdmissibleAbsValues
open scoped Classical
namespace RPH.Factor
variable {k D : ℕ} {F G : Family k ℚ}

theorem finite_multiply (hf : F.Monic) (hg : G.Monic) (hd : totalDegree (F*G) ≤ D)
    (v : FinitePlace ℚ) : maximum v.val (F*G) = maximum v.val F * maximum v.val G := by
  have hF := (dvd_degree (hf.mul hg).ne_zero (dvd_mul_right F G)).trans hd
  have hG := (dvd_degree (hf.mul hg).ne_zero (dvd_mul_left G F)).trans hd
  rw [maximum_gauss (hf.mul hg) hd,maximum_gauss hf hF,maximum_gauss hg hG,map_mul]
  exact gaussNorm_mul (FinitePlace.add_le v) zero_lt_one _ _

theorem infinite_multiply (k D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (F G : Family k ℚ), F.Monic → G.Monic → totalDegree (F*G) ≤ D →
      ∀ v : InfinitePlace ℚ, c * (maximum v.val F * maximum v.val G) ≤ maximum v.val (F*G) := by
  let N := (D+1)^k * D
  obtain ⟨c,hc,hm⟩ := compact_bound N
  refine ⟨c,hc,fun F G hf hg hd v => ?_⟩
  have hF := (dvd_degree (hf.mul hg).ne_zero (dvd_mul_right F G)).trans hd
  have hG := (dvd_degree (hf.mul hg).ne_zero (dvd_mul_left G F)).trans hd
  have f := (encode_monic hf hF).2
  have g := (encode_monic hg hG).2
  have h : (encode D k F * encode D k G).natDegree ≤ N+N :=
    natDegree_mul_le.trans (Nat.add_le_add f g)
  rw [maximum_gauss (hf.mul hg) hd,maximum_gauss hf hF,maximum_gauss hg hG,map_mul,
    real_maximum v f,real_maximum v g,real_maximum v h,← real_multiply f g]
  exact hm _ _

def finitePart (F : Family k ℚ) : ℝ :=
  ∏ᶠ v : nonarchAbsVal, maximum v.val F

theorem finitePart_nonneg (hf : F.Monic) : 0 ≤ finitePart F :=
  finprod_nonneg (fun v => zero_le_one.trans (maximum_ge hf v.val))

theorem finitePart_le (hf : F.Monic) (hg : G.Monic) (hd : G ∣ F) :
    finitePart G ≤ finitePart F := by
  have hs {A : Family k ℚ} (ha : A.Monic) :
      Function.HasFiniteMulSupport (fun v : nonarchAbsVal => maximum v.val A) := by
    have := tuple_ne ha
    unfold maximum
    fun_prop (disch := assumption)
  refine finprod_le_finprod₀ (hs hg) (fun v => zero_le_one.trans (maximum_ge hg v.val)) (hs hf) ?_
  obtain ⟨P,rfl⟩ := hd
  have hp := hg.of_mul_monic_left hf
  intro v
  change maximum v.val G ≤ maximum v.val (G * P)
  rw [finite_multiply hg hp le_rfl (show FinitePlace ℚ from v)]
  exact le_mul_of_one_le_right (zero_le_one.trans (maximum_ge hg _)) (maximum_ge hp _)

theorem mulHeight_places (hf : F.Monic) :
    mulHeight (coeffTuple F) = maximum Rat.infinitePlace.val F * finitePart F := by
  rw [NumberField.mulHeight_eq (tuple_ne hf),Fintype.prod_unique]
  change (⨆ i, Rat.infinitePlace (coeffTuple F i)) ^ Rat.infinitePlace.mult * _ = _
  rw [Rat.isReal_infinitePlace.mult_eq_one,pow_one]
  rfl

end RPH.Factor
