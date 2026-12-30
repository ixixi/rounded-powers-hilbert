module

public import RPH.SparseSolve

@[expose] public section


/-! Control the extremal Laurent exponents without extending scalars. -/
noncomputable section
open scoped Classical
open RPH.Laurent AddMonoidAlgebra Finset
namespace RPH.Sparse

variable {s : ℕ} {I : Type} [Fintype I] {J : I → Fin s → R s}

/-- An upper bound for Laurent support in one direction. -/
def Bdd (w : Exponent s 0 →+ ℤ) (n : ℤ) (h : R s) :=
  ∀ u ∈ h.coeff.support, w u ≤ n

namespace Bdd
variable {w : Exponent s 0 →+ ℤ} {n m : ℤ} {f g : R s}
theorem zero (w : Exponent s 0 →+ ℤ) (n : ℤ) : Bdd w n 0 := by simp [Bdd]
theorem mono_bound (h : Bdd w n f) (he : n ≤ m) : Bdd w m f := fun x hx => (h x hx).trans he
theorem add (hf : Bdd w n f) (hg : Bdd w n g) : Bdd w n (f+g) := by
  intro u hu
  by_contra h
  have h₁ : f.coeff u = 0 := Finsupp.notMem_support_iff.mp fun hu => h (hf u hu)
  have h₂ : g.coeff u = 0 := Finsupp.notMem_support_iff.mp fun hu => h (hg u hu)
  exact Finsupp.mem_support_iff.mp hu (by simp [h₁,h₂])
theorem sub (hf : Bdd w n f) (hg : Bdd w n g) : Bdd w n (f-g) := by
  intro u hu
  by_contra h
  have h₁ : f.coeff u = 0 := Finsupp.notMem_support_iff.mp fun hu => h (hf u hu)
  have h₂ : g.coeff u = 0 := Finsupp.notMem_support_iff.mp fun hu => h (hg u hu)
  exact Finsupp.mem_support_iff.mp hu (by simp [h₁,h₂])
theorem sum {ι : Type} (t : Finset ι) (x : ι → R s)
    (h : ∀ i ∈ t, Bdd w n (x i)) : Bdd w n (∑ i ∈ t, x i) := by
  induction t using Finset.induction_on with
  | empty => simpa using zero w n
  | @insert i t hi ih =>
    rw [sum_insert hi]
    exact (h _ (mem_insert_self _ _)).add (ih (fun j hj => h _ (mem_insert_of_mem hj)))
theorem mul (hf : Bdd w n f) (hg : Bdd w m g) : Bdd w (n + m) (f*g) :=
  (product_support_iff w f g _).mpr fun x hx y hy => add_le_add (hf x hx) (hg y hy)
theorem deriv (hf : Bdd w n f) (i : Fin s) : Bdd w n (euler i f) :=
  fun u hu => hf u (Finsupp.mem_support_iff.mpr
    (right_ne_zero_of_mul (show (atIdx i u : ℂ) * f.coeff u ≠ 0 from
      Finsupp.mem_support_iff.mp hu)))
theorem monomial (i : Fin s) (e : ℤ) (c : ℂ) :
    Bdd (weight i) e (mono i e c) := by
  intro u hu
  have ht : u = toLex (toLex (Pi.single i e),toLex 0) := by
    exact Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
  rw [ht]
  change (Pi.single i e : Fin s → ℤ) i ≤ e
  simp
end Bdd

variable {h : R s} {q : I → R s}

/-- Solving the system without the indicated column preserves both exponent bounds. -/
theorem System.bdd (H : System J h q) (ho : CanOmit J) {w : Exponent s 0 →+ ℤ}
    (a : Fin s) (hw : ∀ x, atIdx a x = 0 → w x = 0)
    {n : ℤ} (hb : Bdd w n h) (j : I) : Bdd w n (q j) := by
  obtain ⟨D,U,hD,hd,hU,hu⟩ := ho a j
  obtain ⟨x,hx⟩ := Finsupp.support_nonempty_iff.mpr (show D.coeff ≠ 0 from
    fun he => hD (AddMonoidAlgebra.ext he))
  have hq : Bdd w n (q j * D) := by
    rw [← extract hu q]
    simp_rw [← H _]
    apply Bdd.sum
    intro i _
    have h₀ : Bdd w 0 (U i) := fun u h => (hw u (hU i u h)).le
    simpa only [zero_add] using h₀.mul (hb.deriv i)
  intro y hy
  have hy' := (product_support_iff w _ _ _).mp hq y hy x hx
  rwa [hw x (hd x hx),add_zero] at hy'

/-- In the top positive row the upper exponent bound improves by at least one. -/
theorem strict_drop (E : I → ℕ) (A B : I → Fin s → ℂ) (hi : Function.Injective E)
    (ha : ∀ j i, A j i ≠ 0) (ho : CanOmit (jac E A B))
    (H : System (jac E A B) h q) (a : Fin s) (j : I) (hj : 0 < E j)
    (hq : ∀ k, E j < E k → q k = 0)
    {n : ℤ} (hb : Bdd (weight a) n h) : Bdd (weight a) (n-1) (q j) := by
  have hq' (k : I) := H.bdd ho a (w := weight a) (fun _ h => h) hb k
  let z := (univ.erase j).sum (fun k => q k * jac E A B k a)
  have hz : Bdd (weight a) (n + ((E j : ℤ) - 1)) z := by
    apply Bdd.sum
    intro k hk
    by_cases hm : E j < E k
    · rw [hq k hm,zero_mul]; exact Bdd.zero _ _
    have ht := lt_of_le_of_ne (le_of_not_gt hm) (fun h => (mem_erase.mp hk).1 (hi h))
    exact (hq' k).mul (((Bdd.monomial a (E k) (A k a)).mono_bound (by omega)).add
      ((Bdd.monomial a (-(E k : ℤ)) (B k a)).mono_bound (by omega)))
  have he : q j * mono a (E j) (A j a) =
      (euler a h - z) - q j * mono a (-(E j : ℤ)) (B j a) := by
    rw [H a,← add_sum_erase _ _ (mem_univ j)]
    change _ = (q j * (_ + _) + z - z) - _
    ring
  have ht : Bdd (weight a) (n + ((E j : ℤ) - 1)) (q j * mono a (E j) (A j a)) := by
    rw [he]
    exact (((hb.deriv a).mono_bound (by omega)).sub hz).sub
      (((hq' j).mul (Bdd.monomial a (-(E j : ℤ)) (B j a))).mono_bound (by omega))
  let u : Exponent s 0 := toLex (toLex (Pi.single a (E j : ℤ)),toLex 0)
  have hu : u ∈ (mono a (E j) (A j a)).coeff.support := by
    simpa [mono,u,Finsupp.mem_support_iff] using ha j a
  have he' : weight a u = E j := by
    change (Pi.single a (E j : ℤ) : Fin s → ℤ) a = _
    simp
  intro v hv
  have h' := (product_support_iff (weight a) _ _ _).mp ht v hv u hu
  rw [he'] at h'
  omega

end RPH.Sparse
