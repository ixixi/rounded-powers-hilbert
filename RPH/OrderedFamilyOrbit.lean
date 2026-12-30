module

public import RPH.OrderedFamilyScale
public import RPH.OrderedFamilyFlip

@[expose] public section


/-! Comparing two points of one geometric fibre. The permutation and the
lift changes here are algebraic relabellings, independent of monodromy. -/
noncomputable section
open Polynomial
namespace RPH.Ordered.Family
variable {s N : ℕ} {R K : Type} [CommRing R] [Field K] {p : R[X]} {ρ : Rˣ}
  {φ : R →+* K} {z y : Fin s → K}

theorem orders_permutation (hs : p.Separable) (hz : Orders p s φ z) (hy : Orders p s φ y) :
    ∃! τ : Equiv.Perm (Fin s), ∀ i, z i = y (τ i) := by
  have h : (p.map φ).Separable := hs.map
  unfold Orders at hz hy
  have hz' : Function.Injective z := separable_prod_X_sub_C_iff.mp (hz ▸ h)
  have hy' : Function.Injective y := separable_prod_X_sub_C_iff.mp (hy ▸ h)
  have he (i) : ∃ j, z i = y j := by
    have e := congrArg (eval (z i)) (hz.symm.trans hy)
    rw [eval_prod,eval_prod,Finset.prod_eq_zero (Finset.mem_univ i) (by simp),
      eq_comm,Finset.prod_eq_zero_iff] at e
    obtain ⟨j,_,hj⟩ := e
    exact ⟨j,by simpa [sub_eq_zero] using hj⟩
  choose f hf using he
  have hi : Function.Injective f := by
    intro i j h
    apply hz'
    rw [hf,hf,h]
  exact ⟨Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨hi,rfl⟩),hf,fun τ h =>
    Equiv.ext (fun i => hy' ((h i).symm.trans (hf i)))⟩

theorem free_nonzero (hc : IsUnit (p.eval 0)) (hn : 0 < N)
    (hy : Free p s N φ y) (i) : y i ≠ 0 := by
  have hu := hc.map φ
  unfold Free Orders at hy
  rw [← eval_map_apply,hy,eval_prod] at hu
  have hi : IsUnit (y i ^ N) := by simpa using IsUnit.prod_univ_iff.mp hu i
  exact ((isUnit_pow_iff hn.ne').mp hi).ne_zero

theorem free_orbit (hs : p.Separable) (hc : IsUnit (p.eval 0)) (hn : 0 < N)
    (hy : Free p s N φ y) (hz : Free p s N φ z) :
    ∃ (τ : Equiv.Perm (Fin s)) (a : Fin s → K), (∀ i, a i ^ N = 1) ∧ z = a * (y ∘ τ) := by
  obtain ⟨τ,hτ⟩ := (orders_permutation hs hz hy).exists
  have h := free_nonzero hc hn hy
  refine ⟨τ,fun i => z i / y (τ i),fun i => ?_,?_⟩
  · rw [div_pow,hτ i,div_self (pow_ne_zero N (h _))]
  · exact funext fun i => (div_mul_cancel₀ _ (h _)).symm

theorem product_orbit (hs : p.Separable) (hy : Product p s N ρ φ y)
    (hz : Product p s N ρ φ z) :
    ∃ (τ : Equiv.Perm (Fin s)) (a : Fin s → K),
      (∀ i, a i ^ N = 1) ∧ (∏ i, a i = 1) ∧ z = a * (y ∘ τ) := by
  obtain ⟨τ,hτ⟩ := (orders_permutation hs hz.1 hy.1).exists
  have h0 : φ ρ.val ≠ 0 := (ρ.isUnit.map φ).ne_zero
  have h (i) : y i ≠ 0 := Finset.prod_ne_zero_iff.mp
    (show ∏ i, y i ≠ 0 from hy.2.symm ▸ h0) i (Finset.mem_univ i)
  refine ⟨τ,fun i => z i / y (τ i),fun i => ?_,?_,?_⟩
  · rw [div_pow,hτ i,div_self (pow_ne_zero N (h _))]
  · rw [Finset.prod_div_distrib,Equiv.prod_comp τ,hz.2,hy.2,div_self h0]
  · exact funext fun i => (div_mul_cancel₀ _ (h _)).symm

theorem same_trace {u v : K} (hu : u ≠ 0) (hv : v ≠ 0)
    (he : u + u⁻¹ = v + v⁻¹) : u = v ∨ u = v⁻¹ := by
  have h : (u - v) * (u - v⁻¹) = 0 := by
    linear_combination u * he - mul_inv_cancel₀ hu + mul_inv_cancel₀ hv
  simpa only [mul_eq_zero,sub_eq_zero] using h

theorem pair_orbit (hs : p.Separable) (hn : 0 < N)
    (hy : Pair p s N φ y) (hz : Pair p s N φ z) :
    ∃ (τ : Equiv.Perm (Fin s)) (b : Fin s → Bool) (a : Fin s → K),
      (∀ i, a i ^ N = 1) ∧ z = a * reflect b (y ∘ τ) := by
  obtain ⟨ny,hy'⟩ := (pair_iff φ y).mp hy
  obtain ⟨nz,hz'⟩ := (pair_iff φ z).mp hz
  obtain ⟨τ,hτ⟩ := (orders_permutation hs hz' hy').exists
  have he (i) : ∃ b : Bool, z i ^ N = (if b then Ring.inverse (y (τ i)) else y (τ i)) ^ N := by
    rcases same_trace (nz i) (ny (τ i)) (hτ i) with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,by simpa only [Ring.inverse_eq_inv,inv_pow,ite_true] using h⟩
  choose b hb using he
  let w := reflect b (y ∘ τ)
  have hw (i) : z i ^ N = w i ^ N := hb i
  have h (i) : w i ≠ 0 := fun h => nz i (by rw [hw,h,zero_pow hn.ne'])
  refine ⟨τ,b,fun i => z i / w i,fun i => ?_,?_⟩
  · rw [div_pow,hw,div_self (pow_ne_zero N (h _))]
  · exact funext fun i => (div_mul_cancel₀ _ (h i)).symm

end RPH.Ordered.Family
