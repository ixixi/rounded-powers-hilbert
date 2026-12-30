module

public import RPH.Threshold

@[expose] public section


/-! Degrees, units and the types of exceptional powers. -/
noncomputable section
open Polynomial
open scoped Classical
namespace RPH.Edge

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {s : K →ₐ[ℚ] ℂ} {x : K}

def Small (s : K →ₐ[ℚ] ℂ) (x : K) : Prop :=
  ∀ σ : K ≃ₐ[ℚ] K, σ x ≠ x → ‖s (σ x)‖ ≤ 1

def Circle (s : K →ₐ[ℚ] ℂ) (x : K) : Prop :=
  ∃ σ : K ≃ₐ[ℚ] K, ‖s (σ x)‖ = 1

def principal (x : K) : (minpoly ℚ x).rootSet K :=
  ⟨x,mem_rootSet.mpr ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _),minpoly.aeval _ _⟩⟩

theorem conjugate (x : K) (j : (minpoly ℚ x).rootSet K) :
    ∃ σ : K ≃ₐ[ℚ] K, j.val = σ x := by
  let : Fact (((minpoly ℚ x).map (algebraMap ℚ K)).Splits) := ⟨Normal.splits inferInstance _⟩
  obtain ⟨σ,e,he,h⟩ := Rank.send_root
    (minpoly.irreducible (Algebra.IsIntegral.isIntegral _)) (principal x) j
  exact ⟨σ,by rw [← he,h]; rfl⟩

theorem card_roots (x : K) :
    Fintype.card ((minpoly ℚ x).rootSet K) = (minpoly ℚ x).natDegree :=
  card_rootSet_eq_natDegree (minpoly.irreducible (Algebra.IsIntegral.isIntegral _)).separable
    (Normal.splits inferInstance _)

theorem root_bound (hs : Small s x) (j : (minpoly ℚ x).rootSet K) (hj : j ≠ principal x) :
    ‖s j.val‖ ≤ 1 := by
  obtain ⟨σ,hσ⟩ := conjugate x j
  rw [hσ]
  exact hs σ fun h => hj (Subtype.ext (hσ.trans h))

theorem power_degree (hx : 1 < ‖s x‖) (hs : Small s x) {n : ℕ} (hn : 0 < n) :
    (minpoly ℚ (x^n)).natDegree = (minpoly ℚ x).natDegree := by
  let : Fact (((minpoly ℚ x).map (algebraMap ℚ K)).Splits) := ⟨Normal.splits inferInstance _⟩
  have inj := Rank.powers_injective (minpoly.irreducible (Algebra.IsIntegral.isIntegral _))
    s.toRingHom (principal x) hx (root_bound hs) hn
  have hm (j : (minpoly ℚ x).rootSet K) : j.val^n ∈ (minpoly ℚ (x^n)).rootSet K := by
    obtain ⟨σ,hσ⟩ := conjugate x j
    rw [hσ,← map_pow]
    exact rootSet_mapsTo σ.toAlgHom (principal (x^n)).property
  let f : (minpoly ℚ x).rootSet K → (minpoly ℚ (x^n)).rootSet K := fun j => ⟨_,hm j⟩
  have hi : Function.Injective f := fun _ _ h => inj (congrArg Subtype.val h)
  have ho : Function.Surjective f := by
    intro j
    obtain ⟨σ,hσ⟩ := conjugate (x^n) j
    refine ⟨⟨σ x,rootSet_mapsTo σ.toAlgHom (principal x).property⟩, Subtype.ext ?_⟩
    exact (map_pow σ x n).symm.trans hσ.symm
  rw [← card_roots,← card_roots x]
  exact (Fintype.card_congr (Equiv.ofBijective f ⟨hi,ho⟩)).symm

omit [IsGalois ℚ K] in
theorem power_type (hs : Small s x) {n : ℕ} (hn : 0 < n) :
    Small s (x^n) ∧ (Circle s (x^n) ↔ Circle s x) ∧
      (IsIntegral ℤ (x^n)⁻¹ ↔ IsIntegral ℤ x⁻¹) := by
  refine ⟨fun σ h => ?_,⟨?_,?_⟩,?_⟩
  · rw [map_pow,map_pow,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hs σ (fun e => h (by rw [map_pow,e])))
  · rintro ⟨σ,hσ⟩
    rw [map_pow,map_pow,norm_pow] at hσ
    exact ⟨σ,(pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp (hσ.trans (one_pow n).symm)⟩
  · rintro ⟨σ,hσ⟩
    exact ⟨σ,by rw [map_pow,map_pow,norm_pow,hσ,one_pow]⟩
  · rw [← inv_pow]
    exact ⟨IsIntegral.of_pow hn,fun h => h.pow _⟩

theorem power_rank (hx : 1 < ‖s x‖) (hs : Small s x) {n : ℕ} (hn : 0 < n) :
    conjugateRank s (x^n) = conjugateRank s x := by
  have ht := power_type hs hn
  unfold conjugateRank
  dsimp only
  rw [power_degree hx hs hn,ht.2.2]
  simp only [Circle] at ht
  simp only [ht.2.1]

theorem salem_degree (hx : 1 < ‖s x‖) (hs : Small s x) (hc : Circle s x) :
    4 ≤ (minpoly ℚ x).natDegree := by
  let p := minpoly ℚ x
  have hp : Irreducible p := minpoly.irreducible (Algebra.IsIntegral.isIntegral _)
  let : Fact ((p.map (algebraMap ℚ K)).Splits) := ⟨Normal.splits inferInstance _⟩
  obtain ⟨σ,hσ⟩ := hc
  let γ : p.rootSet K := ⟨σ x,rootSet_mapsTo σ.toAlgHom (principal x).property⟩
  obtain ⟨he,b,hb,-⟩ := Rank.salem_rank hp s (principal x) hx (root_bound hs) γ hσ
  change 4 ≤ p.natDegree
  by_contra h
  obtain ⟨i,hi⟩ := hb (principal x)
  obtain ⟨j,hj⟩ := hb γ
  have hij : j = i := Fin.ext (by omega)
  rw [hij] at hj
  have h1 : ‖s (b i).val‖ = 1 := by
    have hg : ‖s γ.val‖ = 1 := hσ
    rcases hj with hj|hj
    · rwa [hj] at hg
    · rwa [hj,map_inv₀,norm_inv,inv_eq_one] at hg
  have hh : 1 < ‖s (principal x).val‖ := hx
  rcases hi with hi|hi
  · rw [hi,h1] at hh; exact lt_irrefl _ hh
  · rw [hi,map_inv₀,norm_inv,h1,inv_one] at hh; exact lt_irrefl _ hh

end RPH.Edge
