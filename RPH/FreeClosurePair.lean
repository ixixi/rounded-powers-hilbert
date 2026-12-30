module

public import RPH.FreeClosurePairAction
public import RPH.FreeClosureDescent

@[expose] public section


/-! Algebraic closure for reciprocal pairs. -/
noncomputable section
open scoped Classical
namespace RPH.FreeClosure
open Coordinate ClosedFibres Newton

variable {s d N : ℕ} {K : Type} [Field K] [Algebra ℂ K]

attribute [local instance 2000] chartAlgebra

omit [Algebra ℂ K] in
theorem side_fibre {x y : Kˣ} (h : side N x = side N y) :
    x ^ N = y ^ N ∨ x ^ N = (y⁻¹) ^ N := by
  let a := (↑(x ^ N) : K)
  let b := (↑(y ^ N) : K)
  have ha : a ≠ 0 := (x ^ N).ne_zero
  have hb : b ≠ 0 := (y ^ N).ne_zero
  simp only [side,Units.val_inv_eq_inv_val] at h
  have he : (a - b) * (a - b⁻¹) = 0 := by
    change a + a⁻¹ = b + b⁻¹ at h
    calc
      _ = a * (a + a⁻¹ - (b + b⁻¹)) := by
        field_simp
        ring
      _ = 0 := by rw [h,sub_self,mul_zero]
  rcases mul_eq_zero.mp he with e | e
  · exact Or.inl (Units.ext (sub_eq_zero.mp e))
  · right
    apply Units.ext
    rw [inv_pow,Units.val_inv_eq_inv_val]
    exact sub_eq_zero.mp e

theorem side_one (hd : d ≤ s) (hn : 0 < N) (p : A (s+1))
    (hp : Over (topE d (side N ∘ @Y (s+1))) p) (y : Fin (s+1) → Kˣ)
    (i : Fin (s+1)) (u : Kˣ) (h : side N u = side N (y i)) :
    atUnits (Function.update y i u) p = atUnits y p := by
  rcases side_fibre h with h' | h'
  · obtain ⟨a,ha,rfl⟩ := phase hn h'
    have he : reflect a i (reflect 1 i y) =
        Function.update y i (cunit K a * y i) := by simp [reflect]
    rw [← he,side_reflect hd hn p hp _ i a ha,side_reflect hd hn p hp _ i 1 (one_pow N)]
  · obtain ⟨a,ha,rfl⟩ := phase hn h'
    exact side_reflect hd hn p hp y i a ha

theorem side_transitive (hd : d ≤ s) (hn : 0 < N) (p : A (s+1))
    (hp : Over (topE d (side N ∘ @Y (s+1))) p)
    (f g : A (s+1) →ₐ[ℂ] K) (π : Equiv.Perm (Fin (s+1)))
    (h : ∀ i, f (side N (Y i)) = g (side N (Y (π i)))) : f p = g p := by
  let H := fun y : Fin (s+1) → Kˣ => atUnits y p
  let x := push f ∘ Y
  let y := push g ∘ Y
  have hf : atUnits x = f := units_ext (by intro i; rw [atUnits_Y]; rfl)
  have hg : atUnits y = g := units_ext (by intro i; rw [atUnits_Y]; rfl)
  have hxy : H x = H (y ∘ π) := by
    refine single_action H (side N) (side_one (K := K) hd hn p hp) x (y ∘ π) ?_
    intro i
    have he := h i
    rw [side_map,side_map] at he
    exact he
  have hs := perm_action H (fun _ => True) (by simp)
    (fun a _ i j hij => side_swap hd hn p hp a i j hij) y trivial π
  rw [← hf,← hg]
  exact hxy.trans hs

theorem pair (s d N : ℕ) (hd : d < s) (hn : 0 < N) : ReciprocalCase s d N := by
  cases s with
  | zero => omega
  | succ s =>
    let w := Reciprocal.sides (StandardSums.free (s+1) N)
    have he : emb (s+1) ∘ (side N ∘ Y) = w := by
      funext i
      rw [Function.comp_apply,Function.comp_apply,side_map,side,Units.val_inv_eq_inv_val,
        Units.val_pow_eq_pow_val,push_val,emb_Y]
      rfl
    have := normal (s+1)
    refine torus_descent (R := A (s+1)) hd.le (side N ∘ Y) w he
      (Dominance.dom_pair hn le_rfl) ?_ ?_
    · intro i
      exact IntermediateField.subset_adjoin _ _ ⟨Fin.castLE (Fintype.card_fin _).le i,rfl⟩
    · intro p hp K _ _ f g π h
      exact side_transitive (by omega) hn p hp f g π h

end RPH.FreeClosure
