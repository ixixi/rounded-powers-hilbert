module

public import RPH.Coordinate

@[expose] public section


/-! A scaled monomial basis can be absorbed before a common power. -/
noncomputable section
open scoped Classical
open Finset IntermediateField
namespace RPH.CharacterChange
open Survivors Coordinate

variable {s : ℕ}

theorem expansion (v : Fin s → ℤ) :
    character 1 v = ∏ i, (coord i) ^ v i := by simp [character,coord,pol]

theorem nonzero (v : Fin s → ℤ) : character 1 v ≠ 0 := by
  rw [expansion]
  exact prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (coord_ne i)

theorem add (v w : Fin s → ℤ) :
    character 1 (v+w) = character 1 v * character 1 w := by
  simp only [expansion,Pi.add_apply,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => zpow_add₀ (coord_ne i) _ _

theorem scale (n : ℤ) (v : Fin s → ℤ) : character 1 (n • v) = character 1 v ^ n := by
  rw [expansion,expansion,← Finset.prod_zpow]
  refine prod_congr rfl (fun i _ => ?_)
  rw [Pi.smul_apply,smul_eq_mul,mul_comm,zpow_mul]

theorem power (n : ℕ) (v : Fin s → ℤ) : character n v = character 1 v ^ n := by
  rw [expansion,← prod_pow]
  refine prod_congr rfl (fun i _ => ?_)
  change (coord i ^ n) ^ v i = _
  rw [← zpow_natCast,← zpow_natCast,← zpow_mul,← zpow_mul,mul_comm]

theorem contains (w : Fin s → Fin s → ℤ)
    (hw : ⊤ ≤ Submodule.span ℤ (Set.range w))
    (T : IntermediateField ℂ (F s)) (h : ∀ i, character 1 (w i) ∈ T)
    (v : Fin s → ℤ) : character 1 v ∈ T := by
  have hs := hw (show v ∈ (⊤ : Submodule ℤ (Fin s → ℤ)) from trivial)
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact h i
  | zero => simp [expansion]
  | add x y hx hy h₁ h₂ => rw [add]; exact T.mul_mem h₁ h₂
  | smul n x hx h₁ => rw [scale]; exact zpow_mem h₁ _

theorem scaled_equiv (w : Fin s → Fin s → ℤ)
    (hw : ⊤ ≤ Submodule.span ℤ (Set.range w))
    (b : Fin s → ℂ) (hb : ∀ i, b i ≠ 0) :
    ∃ φ : F s ≃ₐ[ℂ] F s, ∀ i, φ (coord i) =
      algebraMap ℂ (F s) (b i) * character 1 (w i) := by
  let y := fun i => algebraMap ℂ (F s) (b i) * character 1 (w i)
  let T := adjoin ℂ (Set.range y)
  have h (i) : character 1 (w i) ∈ T := by
    have hi : y i ∈ T := subset_adjoin _ _ (Set.mem_range_self i)
    have h₀ : algebraMap ℂ (F s) (b i) ≠ 0 := (map_ne_zero_iff _ (algebraMap ℂ (F s)).injective).mpr (hb i)
    simpa [y, h₀] using T.div_mem hi (T.algebraMap_mem (b i))
  apply frame_equiv y
  intro i
  have H : character 1 (Pi.single i 1) = coord i := by
    rw [expansion,Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  exact H ▸ contains w hw T h (Pi.single i 1)

theorem translated_power (w : Fin s → Fin s → ℤ)
    (hw : ⊤ ≤ Submodule.span ℤ (Set.range w))
    (b : Fin s → ℂ) (hb : ∀ i, b i ≠ 0) (u N : ℕ) (hu : 0 < u) (hN : 0 < N) :
    ∃ φ : F s ≃ₐ[ℂ] F s, ∀ i, φ (coord i ^ (N*u)) =
      algebraMap ℂ (F s) (b i) * character N (u • w i) := by
  have hn := Nat.mul_pos hN hu
  choose c hc using (fun i => IsAlgClosed.exists_pow_nat_eq (b i) hn)
  have hc₀ (i) : c i ≠ 0 := by
    intro hh
    exact hb i (by rw [← hc i,hh,zero_pow hn.ne'])
  obtain ⟨φ,hφ⟩ := scaled_equiv w hw c hc₀
  refine ⟨φ,fun i => ?_⟩
  rw [map_pow,hφ,mul_pow,← map_pow,hc,character_nsmul,power N,pow_mul]

end RPH.CharacterChange
