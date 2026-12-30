module

public import RPH.CoeffDegree
public import RPH.SparseThreshold
public import RPH.Visits

@[expose] public section


/-! The optimal frequency for a sparse list is computed modulo the first
exceptional exponent, independently of the auxiliary period. -/
noncomputable section
open scoped Classical
open RPH.Visits
namespace RPH.Sparse
variable {k h : ℕ} {X : ℝ} {D : Fin k → ℕ} {K : Type} [Field K] [NumberField K]

theorem threshold_eq [IsGalois ℚ K] {s : K →ₐ[ℚ] ℂ} {x : K} (he : s x = X)
    (hX : 1 < X) (hm : Coeff.First X h) :
    conjugateRank s (x ^ h) = Main.threshold_rank (X ^ h) := by
  have e := Edge.lift_pow he h
  have ht := Main.types e (one_lt_pow₀ hX hm.1.1.ne')
  have hh : IsIntegral ℤ (x^h) ∧ Edge.Small s (x^h) := by
    rcases hm.1.2 with hp|hs
    · obtain ⟨hi,hs,_⟩ := ht.1.mp hp
      exact ⟨hi,hs⟩
    · obtain ⟨hi,hs,_⟩ := ht.2.mp hs
      exact ⟨hi,hs⟩
  have es := ht.2
  rw [and_iff_right hh.1,and_iff_right hh.2] at es
  have ei : s (x^h)⁻¹ = ((X^h)⁻¹ : ℝ) := by rw [map_inv₀,e,Complex.ofReal_inv]
  simp only [Main.threshold_rank,conjugateRank,Edge.lift_minpoly e,Edge.lift_integral ei,
    es,Edge.Circle]

def density (X : ℝ) (D : Fin k → ℕ) (h : ℕ) : ℝ :=
  rate h (fun c => Fintype.card (survivingRows D h c) < Main.threshold_rank (X ^ h))

theorem density_eq (f : Frame (powerTuple X D) K)
    (hX : 1 < X) (hk : 0 < k) (hD : ∀ i, 0 < D i) (hi : Function.Injective D)
    {x : K} (he : f.incl x = X) (hm : Coeff.First X h) (hd : h ∣ f.M) :
    rate f.M f.GoodAt = density X D h := by
  let _ := f.galois
  have he' := Edge.lift_pow he h
  have hint : IsIntegral ℤ x := by
    apply IsIntegral.of_pow hm.1.1
    rw [Edge.lift_integral he']
    exact hm.1.2.elim (fun h => h.2.1) (fun h => h.2.1)
  apply rate_of_dvd f.pos hd
  intro c _
  rw [goodAt f hX hk hD hi he hint (Coeff.first_collapse he hX hm) hd,
    rows_mod,threshold_eq he hX hm]

theorem frequency
    (hX : 1 < X) (ha : IsAlgebraic ℚ X) (hk : 0 < k) (hD : ∀ i, 0 < D i)
    (hi : Function.Injective D) (hm : Coeff.First X h)
    {z : ℕ → Fin k → ℤ}
    (H : ∀ {L : Type} [Field L] [NumberField L] (f : Frame (powerTuple X D) L),
      Maximum z (rate f.M f.GoodAt)) :
    Maximum z (density X D h) := by
  obtain ⟨L,_,_,f,x,he,hd⟩ := frame hX ha D
  let _ := f.galois
  rw [← Coeff.first_collapse he hX hm] at hd
  rw [← density_eq f hX hk hD hi he hm ((dvd_mul_left _ _).trans (hd hm.1.1))]
  exact H f

end RPH.Sparse
