module

public import RPH.BoundaryImage
public import RPH.BoundaryTrace

@[expose] public section


/-! One translate on an infinite subsequence of the precise even
progression in the threshold argument. -/
noncomputable section
open scoped Classical
open RPH.Covers RPH.GeometricField IntermediateField
namespace RPH.Boundary
variable {k r h : ℕ} {K : Type} [Field K] [NumberField K]
    {X : ℝ} (f : Frame (consecutive X r) K)

theorem projection (hX : 1 < X) (hr : 0 < r) {x : K} (he : f.incl x = X)
    (hi : IsIntegral ℤ x) (hh : h = Rank.collapse f.incl x) (hp : 0 < h)
    {q : ℕ} (hm : f.M = h * q) (n : ℕ) (i : Fin r) :
    f.projectedValue (idMap K r) 0 (n*2) i =
      ∑ γ : (minpoly ℚ (x^h)).rootSet K, (γ.val ^ (q*n)) ^ (2*(i.val+1)) := by
  have hd : h ∣ f.M := ⟨q,hm⟩
  let j : Fin (r / 1) := ⟨i.val,by simp⟩
  obtain ⟨_,_,_,_,_,hh₁⟩ := Survivors.survivors f hX hr he hi hh hd
    (by decide : 0 < 1) (c := 0) (by rw [Nat.gcd_zero_right,Nat.div_self hp])
  have hj : Survivors.index r (by decide : 0 < 1) j = i := by
    apply Fin.ext
    simp [Survivors.index,j]
  calc
    _ = f.projectedValue (Survivors.pick r (by decide : 0 < 1)) 0 (n*2) j := by
      simp only [Frame.projectedValue,Finset.sum_apply,Pi.smul_apply]
      apply Finset.sum_congr rfl
      intro u _
      unfold Frame.projected
      split <;> simp [Survivors.pick,idMap,hj]
    _ = _ := by
      rw [hh₁,hm,add_zero,one_mul,mul_assoc h,Nat.mul_div_cancel_left _ hp]
      apply Finset.sum_congr rfl
      intro γ _
      rw [← mul_assoc, pow_mul, pow_mul, pow_mul _ 2]

theorem unbounded_even {S : Set ℕ} (hS : S.Infinite)
    {q : ℕ} (hq : 0 < q) (he : Even q) :
    ∃ T : Set ℕ, T.Infinite ∧ (∀ n ∈ T, Even n) ∧ ∀ n ∈ T, ∃ j ∈ S, n = q*j := by
  refine ⟨(fun i => q*i) '' S,hS.image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hq h),?_,?_⟩
  · rintro _ ⟨j,_,rfl⟩
    exact he.mul_right _
  · rintro _ ⟨j,hj,rfl⟩
    exact ⟨j,hj,rfl⟩

end RPH.Boundary
