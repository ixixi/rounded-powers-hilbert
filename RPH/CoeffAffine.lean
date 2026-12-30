module

public import RPH.CoeffApply

@[expose] public section


/-! Blocks of equal slopes in the time indices d_i*m+b_i.
Slope d_i is represented by (D i).val+1, with signed shifts B i. -/
noncomputable section
open scoped Classical
open Module IntermediateField RPH.Covers
namespace RPH.Coeff
variable {k J : ℕ} {X : ℝ}
variable (X : ℝ) (D : Fin k → Fin J) (B : Fin k → ℤ)

def affine (j : Fin J) (i : Fin k) : ℝ := if D i = j then X ^ (B i) else 0

def times (m : ℕ) (i : Fin k) : ℝ := X ^ ((↑(((D i).val + 1)*m) : ℤ) + B i)

theorem affine_center (hx : X ≠ 0) : center X (affine X D B) = times X D B := by
  funext m i
  rw [times,zpow_add₀ hx,zpow_natCast,pow_mul]
  simp [center,affine,mul_comm]

theorem affine_alg (ha : IsAlgebraic ℚ X) (j : Fin J) (i : Fin k) :
    IsAlgebraic ℚ (affine X D B j i) := by
  unfold affine
  split
  · cases B i with
    | ofNat n => simpa using ha.pow n
    | negSucc n => rw [zpow_negSucc]; exact (ha.pow _).inv
  · exact isAlgebraic_zero

def block (j : Fin J) := fun i : {i // D i = j} => X ^ B i.val

def distinct : Prop :=
  ∀ j, finrank ℚ (Submodule.span ℚ (Set.range (block X D B j))) =
    Fintype.card {i // D i = j}

theorem block_sum (l : Fin k → ℚ) (j : Fin J) :
    ∑ i, (l i : ℝ) * affine X D B j i =
      ∑ i : {i // D i = j}, l i.val • block X D B j i := by
  simp only [affine,mul_ite,mul_zero,← Finset.sum_filter,block,Algebra.smul_def,
    eq_ratCast]
  exact Finset.sum_subtype _ (by simp) _

theorem affine_independent : independent (affine X D B) ↔ distinct X D B := by
  have hi : independent (affine X D B) ↔
      ∀ l : Fin k → ℚ, (∀ j, ∑ i : {i // D i = j}, l i.val • block X D B j i = 0) →
        ∀ i, l i = 0 := by
    simp only [independent, Fintype.linearIndependent_iff,funext_iff,Finset.sum_apply,
      Pi.smul_apply,Pi.zero_apply,← block_sum X D B]
    simp [Algebra.smul_def]
  rw [hi]
  constructor
  · intro H j
    symm
    apply linearIndependent_iff_card_eq_finrank_span.mp
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    let l (s : Fin k) := if h : D s = j then g ⟨s,h⟩ else 0
    have hl (a) : ∑ b : {s // D s = a}, l b.val • block X D B a b = 0 := by
      by_cases h : a = j
      · subst a
        rw [←hg]
        exact Finset.sum_congr rfl (fun b _ => by simp [l,b.property])
      · exact Finset.sum_eq_zero fun b _ => by simp [l, b.property,h]
    simpa [l,i.property] using H l hl i.val
  · intro H l hl i
    have h := H (D i)
    have hi := linearIndependent_iff_card_eq_finrank_span.mpr h.symm
    exact Fintype.linearIndependent_iff.mp hi (fun i => l i.val) (hl (D i)) ⟨i,rfl⟩

def shifted (c : ℕ) (j : Fin J) :=
  fun i : {i // D i = j} => block X D B j i * X ^ ((j.val+1)*c)

def piece (h c : ℕ) (j : Fin J) :=
  Submodule.span ℚ (Set.range (shifted X D B c j)) ⊓ ℚ⟮X^h⟯.toSubalgebra.toSubmodule

theorem shifted_sum (c : ℕ) (l : Fin k → ℚ) (j : Fin J) :
    (∑ i, (l i : ℝ) * affine X D B j i) * X ^ ((j.val+1)*c) =
      ∑ i : {i // D i = j}, l i.val • shifted X D B c j i := by
  rw [block_sum,Finset.sum_mul]
  simp only [shifted,smul_mul_assoc]


theorem affine_rank (hx : X ≠ 0) (hd : distinct X D B) (h c : ℕ) :
    finrank ℚ (space X (affine X D B) h c) = ∑ j, finrank ℚ (piece X D B h c j) := by
  let f : space X (affine X D B) h c →ₗ[ℚ] ((j : Fin J) → piece X D B h c j) :=
    { toFun := fun l j =>
        ⟨(∑ i, (l.val i : ℝ) * affine X D B j i) * X ^ ((j.val+1)*c),
         (Submodule.mem_span_range_iff_exists_fun ℚ).mpr
           ⟨fun i => l.val i.val, (shifted_sum X D B c _ j).symm⟩, l.property j⟩
      map_add' := by
        intro l q
        ext j
        simp [add_mul,Finset.sum_add_distrib]
      map_smul' := by
        intro a l
        ext j
        simp [Algebra.smul_def,←Finset.mul_sum,mul_assoc] }
  have hi : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro l hl
    apply Subtype.ext
    exact funext (Fintype.linearIndependent_iff.mp ((affine_independent X D B).mpr hd)
      l.val (by
        ext j
        have he := congrArg Subtype.val (congrFun hl j)
        change (∑ i, (l.val i : ℝ) * affine X D B j i) * X ^ ((j.val+1)*c) = 0 at he
        have he' := (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ hx)
        simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply]
        simpa [Algebra.smul_def] using he'))
  have hs : Function.Surjective f := by
    intro v
    have hv (j : Fin J) := (Submodule.mem_span_range_iff_exists_fun ℚ
      (v := shifted X D B c j)).mp (v j).property.1
    choose g hg using hv
    let l (i : Fin k) := g (D i) ⟨i,rfl⟩
    have he (j) : (∑ i, (l i : ℝ) * affine X D B j i) * X ^ ((j.val+1)*c) = (v j).val := by
      rw [shifted_sum,←hg]
      apply Finset.sum_congr rfl
      rintro ⟨i,rfl⟩ _
      rfl
    have hl : l ∈ space X (affine X D B) h c := by
      rw [mem_space]
      intro j
      rw [he]
      exact (v j).property.2
    exact ⟨⟨l,hl⟩,funext (fun j => Subtype.ext (he j))⟩
  have hf (j : Fin J) : FiniteDimensional ℚ (piece X D B h c j) := by
    have : FiniteDimensional ℚ (Submodule.span ℚ (Set.range (shifted X D B c j))) :=
      Module.Finite.span_of_finite ℚ (Set.finite_range _)
    exact Submodule.finiteDimensional_of_le inf_le_left
  exact (LinearEquiv.ofBijective f ⟨hi,hs⟩).finrank_eq.trans (finrank_pi_fintype ℚ)

theorem affine_good (hx : X ≠ 0) :
    good X (affine X D B) ↔ distinct X D B ∧
      ∀ h, First X h → ∀ c < h,
        ∑ j, finrank ℚ (piece X D B h c j) < Main.threshold_rank (X^h) := by
  rw [good,affine_independent]
  exact and_congr_right fun hd => by simp only [affine_rank X D B hx hd, First]

theorem affine_times (hx : X ≠ 0) (H : conclusion X (affine X D B))
    (z : ℕ → Fin k → ℤ) (hz : BoundedRoundingAt (times X D B) z) :
    ((distinct X D B ∧ ∀ h, First X h → ∀ c < h,
      ∑ j, finrank ℚ (piece X D B h c j) < Main.threshold_rank (X^h)) ↔ UH ℚ z) ∧
      (UH ℚ z ↔ AllUH z) ∧ (AllUH z ↔ UniformAt (times X D B)) := by
  rw [← affine_good X D B hx, ← affine_center X D B hx]
  rw [← affine_center X D B hx] at hz
  exact H z hz

end RPH.Coeff
