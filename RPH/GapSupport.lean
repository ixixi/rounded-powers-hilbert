module

public import RPH.GapExpansion
public import RPH.GapSeparation

@[expose] public section


/-! Exact coefficients of the characters used to determine the maximal weights. -/
noncomputable section
open RPH.Laurent Finset
open scoped Classical
namespace RPH.SimplePrime.Gap

theorem exponent_inj {s : ℕ} : Function.Injective (fun v : Fin s → ℤ =>
    (exponent v 0 : Exponent s 0)) := by
  intro v u h
  exact congrArg (fun x : Exponent s 0 => ofLex (ofLex x).1) h

theorem exponent_nonzero {s : ℕ} {v : Fin s → ℤ} (h : v ≠ 0) :
    (exponent v 0 : Exponent s 0) ≠ 0 := by
  intro e
  exact h (exponent_inj (e.trans (show (0 : Exponent s 0) = exponent 0 0 from rfl)))

theorem two_terms {I R : Type} [Fintype I] [DecidableEq I] [AddCommMonoid R]
    (g : I → I → R) {i j : I} (hij : i ≠ j)
    (h : ∀ k l, g k l ≠ 0 → i = k ∧ j = l ∨ i = l ∧ j = k) :
    (∑ k, ∑ l ∈ univ.erase k, g k l) = g i j + g j i := by
  have hij' : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun k => ∑ l ∈ univ.erase k, g k l) hij']
  have h₀ : (∑ k ∈ (univ.erase i).erase j, ∑ l ∈ univ.erase k, g k l) = 0 := by
    refine sum_eq_zero fun k hk => sum_eq_zero fun l _ => ?_
    by_contra hn
    exact (h k l hn).elim (fun he => (mem_erase.mp (mem_erase.mp hk).2).1 he.1.symm)
      (fun he => (mem_erase.mp hk).1 he.2.symm)
  rw [h₀,add_zero]
  congr 1
  · apply sum_eq_single_of_mem j hij'
    intro l _ hl
    by_contra hn
    exact (h i l hn).elim (fun he => hl he.2.symm) (fun he => hij he.2.symm)
  · apply sum_eq_single_of_mem i (mem_erase.mpr ⟨hij,mem_univ _⟩)
    intro l _ hl
    by_contra hn
    exact (h j l hn).elim (fun he => hij he.1) (fun he => hl he.1.symm)

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {x : K} {β : ℝ}
  {k : ℕ} {a : ℕ → Fin k → ℝ} (f : LocalFrame a K)
  (he : f.incl x = (β : ℂ)) (ht : Main.Pisot β ∨ Main.Salem β)
  (hr : 2 < Main.threshold_rank β) {w : Roots x → Fin f.s → ℤ}
  (hw : ∀ i, f.value (w i) = i.val ^ f.M) (c : ℕ) (b₁ b₂ : ℤ)

include he ht hr hw in
theorem pair_coeff {i j : Roots x} (hij : i ≠ j) (hne : i.val * j.val ≠ 1) :
    (H x w c b₁ b₂).coeff (exponent (w i + w j) 0) = -2 * (i.val^c * j.val^c) := by
  let u : Exponent f.s 0 := exponent (w i + w j) 0
  let g := fun k l : Roots x =>
    if exponent (w k + w l) 0 = u then k.val^c * l.val^c else 0
  have h₀ : 0 ≠ u := (exponent_nonzero (pair_ne_zero f he ht hr hw hij hne)).symm
  have h₁ (k : Roots x) : exponent (w k) 0 ≠ u :=
    fun h => pair_ne_single f he ht hr hw hij k (exponent_inj h.symm)
  have h₂ (k l : Roots x) (h : g k l ≠ 0) : i = k ∧ j = l ∨ i = l ∧ j = k := by
    by_cases h' : exponent (w k + w l) 0 = u
    · exact pair_eq f he ht hr hw hij hne (exponent_inj h'.symm)
    exact (h (ite_eq_right h')).elim
  have hsum := two_terms g hij h₂
  dsimp only [g] at hsum
  change (H x w c b₁ b₂).coeff u = _
  rw [coeff_H,ite_eq_right h₀,hsum]
  simp only [h₁,↓reduceIte,sum_const_zero]
  simp only [u,add_comm (w j) (w i),↓reduceIte]
  ring

include he ht hr hw in
theorem pair_mem {i j : Roots x} (hij : i ≠ j) (hne : i.val * j.val ≠ 1) :
    exponent (w i + w j) 0 ∈ (H x w c b₁ b₂).coeff.support := by
  rw [Finsupp.mem_support_iff,pair_coeff f he ht hr hw c b₁ b₂ hij hne]
  have h := root_ne_zero f.incl he (ht.elim (·.1) (·.1))
  exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero c (h i)) (pow_ne_zero c (h j)))

include he ht hr hw in
theorem single_mem (hb : b₁ ≠ 0) (i : Roots x) :
    exponent (w i) 0 ∈ (H x w c b₁ b₂).coeff.support := by
  let u : Exponent f.s 0 := exponent (w i) 0
  have h₀ : 0 ≠ u := (exponent_nonzero (single_ne_zero f he ht hw i)).symm
  have h₁ : (∑ k, if exponent (w k) 0 = u then (2 * (b₁ : K)) * k.val ^ c else 0) =
      (2 * (b₁ : K)) * i.val ^ c := by
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · exact ite_eq_left rfl
    intro k _ hk
    exact ite_eq_right fun h => hk (single_inj f he ht hw (exponent_inj h))
  have h₂ : (∑ k, ∑ l ∈ univ.erase k,
      if exponent (w k + w l) 0 = u then k.val^c * l.val^c else 0) = 0 := by
    refine sum_eq_zero fun k _ => sum_eq_zero fun l hl => ?_
    exact ite_eq_right fun h =>
      pair_ne_single f he ht hr hw (mem_erase.mp hl).1.symm i (exponent_inj h)
  change u ∈ _
  rw [Finsupp.mem_support_iff,coeff_H,ite_eq_right h₀,h₁,h₂,sub_zero,zero_sub,neg_ne_zero]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hb))
    (pow_ne_zero c (root_ne_zero f.incl he (ht.elim (·.1) (·.1)) i))

include he ht hr hw in
theorem zero_mem (hp : Main.Pisot β) (hb : b₂ ≠ b₁^2) :
    0 ∈ (H x w c b₁ b₂).coeff.support := by
  have h₁ (i : Roots x) := exponent_nonzero (single_ne_zero f he ht hw i)
  have h₂ : (∑ k, ∑ l ∈ univ.erase k,
      if (exponent (w k + w l) 0 : Exponent f.s 0) = 0 then k.val^c * l.val^c else 0) = 0 := by
    refine sum_eq_zero fun k _ => sum_eq_zero fun l hl => ?_
    have hkl := (mem_erase.mp hl).1.symm
    exact ite_eq_right (exponent_nonzero (pair_ne_zero f he ht hr hw hkl
      (pair_ne_one f he hr hp k l hkl)))
  rw [Finsupp.mem_support_iff,coeff_H,h₂]
  simp only [h₁,↓reduceIte,sum_const_zero,sub_zero,sub_ne_zero]
  exact_mod_cast hb

end RPH.SimplePrime.Gap
