module

public import RPH.FreeClosureTorus

@[expose] public section


/-! Elementary changes of order and of one lift at a time. -/
noncomputable section
open scoped Classical
open Finset
namespace RPH.FreeClosure
open Coordinate

variable {s d N : ℕ} {I B C : Type} [Fintype I] [DecidableEq I]

theorem perm_action (H : (I → B) → C) (P : (I → B) → Prop)
    (hp : ∀ x, P x → ∀ π : Equiv.Perm I, P (x ∘ π))
    (hs : ∀ x, P x → ∀ i j, i ≠ j → H (x ∘ Equiv.swap i j) = H x)
    (x : I → B) (hx : P x) (π : Equiv.Perm I) : H (x ∘ π) = H x := by
  induction π using Equiv.Perm.swap_induction_on generalizing x with
  | one => rfl
  | swap_mul π i j hij ih =>
    exact (ih (x ∘ Equiv.swap i j) (hp _ hx _)).trans (hs x hx i j hij)

theorem single_action {D : Type} (H : (I → B) → C) (b : B → D)
    (hs : ∀ (x : I → B) i a, b a = b (x i) → H (Function.update x i a) = H x)
    (x y : I → B) (he : ∀ i, b (x i) = b (y i)) : H x = H y := by
  suffices ∀ S : Finset I, (∀ k ∉ S, x k = y k) → H x = H y from this univ (by simp)
  intro S
  induction S using Finset.induction_on generalizing x with
  | empty => exact fun h => congrArg H (funext fun i => h _ (notMem_empty _))
  | @insert k S hk ih =>
    intro h
    rw [← hs x k (y k) (he k).symm]
    apply ih
    · intro j
      by_cases hj : j = k <;> simp [hj,he]
    · intro j hj
      by_cases h' : j = k
      · simp [h']
      rw [Function.update_of_ne h']
      exact h j (by simp [hj,h'])

section
variable {K : Type} [Field K] [Algebra ℂ K]

theorem phase (hn : 0 < N) {x y : Kˣ} (he : x ^ N = y ^ N) :
    ∃ ζ : ℂˣ, ζ ^ N = 1 ∧ cunit K ζ * y = x := by
  let u := x / y
  have hu : u ^ N = 1 := by simp [u,div_pow,he]
  have hu' : (u : K) ^ N = 1 := by rw [← Units.val_pow_eq_pow_val,hu]; rfl
  have ha : (u : K) ∈ algebraicClosure ℂ K := by
    apply mem_algebraicClosure_iff.mpr
    apply IsIntegral.isAlgebraic
    apply IsIntegral.of_pow hn
    rw [hu']
    exact isIntegral_one
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure ℂ K)] at ha
  obtain ⟨a,ha⟩ := IntermediateField.mem_bot.mp ha
  have hnz : a ≠ 0 := by rintro rfl; rw [map_zero] at ha; exact u.ne_zero ha.symm
  let ζ := Units.mk0 a hnz
  have hζ : cunit K ζ = u := Units.ext ha
  refine ⟨ζ,?_,by rw [hζ,show u = x / y from rfl,div_mul_cancel]⟩
  apply Units.ext
  apply (algebraMap ℂ K).injective
  change (cunit K (ζ ^ N) : K) = (cunit K 1 : K)
  rw [map_pow,hζ,hu,map_one]

theorem unit_root (hn : 0 < N) (a : ℂˣ) : ∃ b : ℂˣ, b ^ N = a := by
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (a : ℂ) hn
  have hb' : b ≠ 0 := by
    rintro rfl
    exact a.ne_zero (hb.symm.trans (zero_pow hn.ne'))
  exact ⟨Units.mk0 b hb',Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hb)⟩

end
end RPH.FreeClosure
