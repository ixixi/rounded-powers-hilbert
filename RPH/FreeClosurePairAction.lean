module

public import RPH.FreeClosurePairSpec

@[expose] public section


/-! Swaps and reflections preserving the reciprocal coefficients. -/
noncomputable section
open scoped Classical
namespace RPH.FreeClosure
open Coordinate

variable {s d N : ℕ} {K : Type} [Field K] [Algebra ℂ K]

abbrev chartAlgebra (n : ℕ) : Algebra ℂ (A n) := inferInstance

attribute [local instance 2000] chartAlgebra

theorem change_tuple (p : A s) (u : Fin s → (A s)ˣ) (hu : atUnits u p = p)
    (y z : Fin s → Kˣ) (h : ∀ k, push (atUnits y) (u k) = z k) :
    atUnits z p = atUnits y p := by
  have he : atUnits z = (atUnits y).comp (atUnits u) := by
    apply units_ext
    intro k
    rw [push_comp,atUnits_Y,atUnits_Y,h]
  rw [he,AlgHom.comp_apply,hu]

theorem specialize_fixed {R : Type} [CommRing R] [Algebra ℂ R]
    (x : Fin d → A s) (p : A s) (hp : Over x p)
    (u : Fin s → (A s)ˣ) (hu : atUnits u ∘ x = x)
    (y : Fin s → Rˣ) (hy : AlgebraicIndependent ℂ (atUnits y ∘ x))
    (h : ∀ k, push (atUnits y) (u k) = y k) :
    atUnits u p = p := by
  apply fixed hp _ hu _ hy
  apply units_ext
  intro k
  rw [push_comp,atUnits_Y,atUnits_Y,h]

theorem side_at {R : Type} [CommRing R] [Algebra ℂ R] (y : Fin s → Rˣ) :
    atUnits y ∘ topE d (side N ∘ Y) = topE d (side N ∘ y) := by
  rw [topE_map]
  congr 1
  funext i
  simp

theorem side_swap (hd : d ≤ s) (hn : 0 < N) (p : A (s+1))
    (hp : Over (topE d (side N ∘ @Y (s+1))) p) (y : Fin (s+1) → Kˣ)
    (i j : Fin (s+1)) (hij : i ≠ j) : atUnits (y ∘ Equiv.swap i j) p = atUnits y p := by
  obtain ⟨v,hv,h⟩ := side_collision hd hn i j hij
  refine change_tuple p (Y ∘ Equiv.swap i j) ?_ y _ (by intro k; simp)
  apply specialize_fixed _ _ hp _ _ v
  · rw [side_at]
    exact h
  · intro k
    by_cases hi : k = i
    · simp [hi,hv]
    by_cases hj : k = j
    · simp [hj,hv]
    simp [Equiv.swap_apply_of_ne_of_ne hi hj]
  · rw [side_at]
    exact topE_perm (Equiv.swap i j) (side N ∘ Y)

def reflect {R : Type} [CommRing R] [Algebra ℂ R] (a : ℂˣ)
    (i : Fin s) (y : Fin s → Rˣ) :=
  Function.update y i (cunit R a * (y i)⁻¹)

theorem reflect_side {R : Type} [CommRing R] [Algebra ℂ R]
    (a : ℂˣ) (ha : a ^ N = 1) (i : Fin s) (y : Fin s → Rˣ) :
    side N ∘ reflect a i y = side N ∘ y := by
  funext k
  by_cases hk : k = i
  · subst k
    simp only [reflect,Function.comp_apply,Function.update_self,side,mul_pow,inv_pow,
      ← map_pow,ha,map_one,one_mul,inv_inv,add_comm]
  · simp [reflect,hk]

theorem side_reflect (hd : d ≤ s) (hn : 0 < N) (p : A (s+1))
    (hp : Over (topE d (side N ∘ @Y (s+1))) p) (y : Fin (s+1) → Kˣ)
    (i : Fin (s+1)) (a : ℂˣ) (ha : a ^ N = 1) :
    atUnits (reflect a i y) p = atUnits y p := by
  obtain ⟨b,hb⟩ := unit_root (a := a) (by decide : 0 < 2)
  obtain ⟨v,hv,h⟩ := side_zero hd hn i b
  refine change_tuple p (reflect a i Y) ?_ y _ ?_
  · apply specialize_fixed _ _ hp _ _ v
    · rw [side_at]
      exact h
    · intro k
      by_cases hk : k = i
      · simp [reflect,hk,hv,← hb,pow_two]
      · simp [reflect,hk]
    · rw [side_at,reflect_side a ha]
  · intro k
    by_cases hk : k = i <;> simp [reflect,hk]

end RPH.FreeClosure
