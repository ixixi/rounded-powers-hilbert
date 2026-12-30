module

public import RPH.Laurent
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section


/-! The kernel after clearing the denominator, and the effect of deleting pivots. -/
noncomputable section
open Module
namespace RPH
section
variable {R J : Type} [CommRing R] [IsDomain R]

/-- The equations here are the coordinates in a field basis after clearing F^a. -/
theorem denominator_kernel {F : R} (hF : Prime F) (a : ℕ) (A : J → R)
    (hA : ∃ j, ¬ F ∣ A j) (f : J → R) (t : R) :
    (∀ j, F^a * f j + t * A j = 0) ↔
    ∃ u : R, t = F^a * u ∧ ∀ j, f j = -(u * A j) := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := hA
    have hd : F^a ∣ t * A i := ⟨-f i, by
      rw [mul_neg, eq_neg_iff_add_eq_zero, add_comm]; exact h i⟩
    obtain ⟨u,hu⟩ := hF.pow_dvd_of_dvd_mul_right _ hi hd
    refine ⟨u, hu, fun j => ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero a hF.ne_zero)
    rw [mul_neg, ← mul_assoc, ← hu, eq_neg_iff_add_eq_zero]
    exact h j
  · rintro ⟨u,rfl,hs⟩ j
    rw [hs, mul_neg, mul_assoc, neg_add_cancel]

end

namespace Laurent
variable {K A J I : Type} [Field K] [AddCommMonoid A] [LinearOrder A]
    [IsOrderedCancelAddMonoid A]

/-- Each `c i` is the maximum on the union of all the coefficient supports.
It need not be positive. Include the denominator itself in the family `P`. -/
def RowMax (w : I → A →+ ℤ) (P : J → AddMonoidAlgebra K A) (c : I → ℤ) : Prop :=
  (∀ i j, ∀ y ∈ (P j).coeff.support, w i y ≤ c i) ∧
    (∀ i, ∃ j, ∃ y ∈ (P j).coeff.support, w i y = c i)

theorem supported_products_iff (w : I → A →+ ℤ) (P : J → AddMonoidAlgebra K A)
    (c : I → ℤ) (hc : RowMax w P c) (B : ℤ) (u : AddMonoidAlgebra K A) :
    (∀ i j, ∀ y ∈ (u * P j).coeff.support, w i y ≤ B) ↔
    ∀ x ∈ u.coeff.support, ∀ i, w i x ≤ B - c i := by
  constructor
  · intro h x hx i
    obtain ⟨j,y,hy,he⟩ := hc.2 i
    rw [← he, le_sub_iff_add_le]
    exact (product_support_iff _ _ _ _).mp (h i j) x hx y hy
  · intro h i j
    apply (product_support_iff _ _ _ _).mpr
    intro x hx y hy
    exact (add_le_add le_rfl (hc.1 i j y hy)).trans (le_sub_iff_add_le.mp (h x hx i))

/-- The actual linear forms used for the Laurent-affine box. -/
def facet {s l : ℕ} (L : ℤ) (j : Fin s) (sgn : Bool) : Exponent s l →+ ℤ where
  toFun e := (if sgn then (ofLex (ofLex e).1) j else - (ofLex (ofLex e).1) j) +
    L * (∑ i, ((ofLex (ofLex e).2) i : ℤ))
  map_zero' := by
    change (if sgn then (0 : ℤ) else -(0 : ℤ)) + L * (∑ _i : Fin l, ((0 : ℕ) : ℤ)) = 0; simp
  map_add' x y := by
    have hu : (ofLex (ofLex (x+y)).1) j = (ofLex (ofLex x).1) j + (ofLex (ofLex y).1) j := rfl
    have hi (i : Fin l) : (ofLex (ofLex (x+y)).2) i = (ofLex (ofLex x).2) i + (ofLex (ofLex y).2) i := rfl
    simp only [hu, hi, Nat.cast_add, Finset.sum_add_distrib]
    split <;> ring

/- The first inclusion is unshifted. The second uses a *translated* index. -/
omit [IsOrderedCancelAddMonoid A] in
theorem sandwich (w : I → A →+ ℤ) (B q : ℤ) (c : I → ℤ)
    (small middle large : Finset A)
    (hs : ∀ x, x ∈ small ↔ ∀ i, w i x ≤ B - q)
    (hm : ∀ x, x ∈ middle ↔ ∀ i, w i x ≤ B - c i)
    (hl : ∀ x, x ∈ large ↔ ∀ i, w i x ≤ B)
    (hq : ∀ i, c i ≤ q) (μ : A) (hμ : ∀ i, w i μ ≤ c i)
    (hinj : Function.Injective fun x => x + μ) :
    small ⊆ middle ∧ (middle.image (· + μ)) ⊆ large ∧
      small.card ≤ middle.card ∧ middle.card ≤ large.card := by
  have hsm : small ⊆ middle := fun x hx => (hm x).mpr fun i =>
    ((hs x).mp hx i).trans (sub_le_sub_left (hq i) _)
  have hml : middle.image (· + μ) ⊆ large := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    apply (hl _).mpr
    intro i
    rw [map_add]
    exact (add_le_add le_rfl (hμ i)).trans (le_sub_iff_add_le.mp ((hm x).mp hx i))
  exact ⟨hsm, hml, Finset.card_le_card hsm, by
    simpa [Finset.card_image_of_injective _ hinj] using Finset.card_le_card hml⟩

theorem zero_of_deleted {w : A →+ ℝ} {G : AddMonoidAlgebra K A} {μ : A}
    (hμ : Leads w G μ) (middle : Finset A) (u : AddMonoidAlgebra K A)
    (hs : u.coeff.support ⊆ middle)
    (hz : ∀ x ∈ middle.image (· + μ), (u*G).coeff x = 0) : u = 0 := by
  by_contra hne
  obtain ⟨x,hx⟩ := exists_lead w hne
  exact Finsupp.mem_support_iff.mp (hx.mul hμ).1 (hz _ (Finset.mem_image_of_mem _ (hs hx.1)))

/-- Exact global sum on the retained rows including the sign of the deletion. -/
theorem retained_weight {ν : Type} [Fintype ν] (w : ν → A →+ ℝ)
    (hprod : ∀ x, ∑ v, w v x = 0) (large middle : Finset A)
    (μ : ν → A) (hsub : ∀ v, middle.image (· + μ v) ⊆ large) :
    (∑ v, ∑ x ∈ large \ middle.image (· + μ v), w v x) =
      -(middle.card : ℝ) * ∑ v, w v (μ v) := by
  have hs (v) : (∑ x ∈ middle.image (· + μ v), w v x) =
      (∑ x ∈ middle, w v x) + middle.card * w v (μ v) := by
    rw [Finset.sum_image (add_left_injective (μ v)).injOn]
    simp [map_add, Finset.sum_add_distrib]
  have ht (S : Finset A) : ∑ v, ∑ x ∈ S, w v x = 0 := by
    rw [Finset.sum_comm]
    simp [hprod]
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun v _ => Finset.sum_sdiff (f := (w v : A → ℝ)) (hsub v))
  simp only [hs, Finset.sum_add_distrib, ht, ← Finset.mul_sum] at he
  rw [neg_mul, eq_neg_iff_add_eq_zero]
  simpa only [zero_add] using he
end Laurent

/-- Place-dependent removed coordinates `d` give the same image of `L`.
The restricted map from the retained rows is a bijection to that image. -/
theorem retained_isomorphism {K V Y Z : Type} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
    (L : V →ₗ[K] Y) (d : V →ₗ[K] Z)
    (hd : finrank K (LinearMap.ker L) = finrank K Z)
    (hp : ∀ v, L v = 0 → d v = 0 → v = 0) :
    Function.Bijective (fun v : LinearMap.ker d => L.rangeRestrict v.val) := by
  have hker : Function.Injective (d.comp (LinearMap.ker L).subtype) := by
    intro x y he
    apply Subtype.ext
    exact sub_eq_zero.mp (hp (x.val-y.val)
      (by rw [map_sub, LinearMap.mem_ker.mp x.property, LinearMap.mem_ker.mp y.property,
        sub_zero]) (by rw [map_sub, sub_eq_zero]; exact he))
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hker
  constructor
  · intro x y he
    apply Subtype.ext
    exact sub_eq_zero.mp (hp (x.val-y.val)
      (by rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val he)
      (by rw [map_sub, LinearMap.mem_ker.mp x.property, LinearMap.mem_ker.mp y.property,
        sub_zero]))
  · rintro ⟨_,x,rfl⟩
    obtain ⟨v,hv⟩ := hsurj (d x)
    have h : x-v.val ∈ LinearMap.ker d := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact hv.symm
    refine ⟨⟨x-v.val,h⟩,Subtype.ext ?_⟩
    change L (x-v.val) = L x
    rw [map_sub, LinearMap.mem_ker.mp v.property, sub_zero]

end RPH
