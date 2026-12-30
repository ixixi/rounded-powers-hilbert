module

public import RPH.LocalPermutationCycle

@[expose] public section


/-! The positive meridian over f(0) acts by a full cycle on one block. -/
noncomputable section
open Polynomial Equiv RPH.RationalCover RPH.LabelTransport
open scoped Classical
namespace RPH.LocalPermutation

variable {V : Finset ℂ} {v : ↥V} {t : Base V} {N d m : ℕ} {f : ℂ[X]}
    {L : Type*} [DecidableEq L] {ζ : ℂ}

def Rotation [NeZero N] (g : Regular (power f N) (power 1 N) V m)
    (e : L ≃ Fiber f 1 V t) (hζ : IsPrimitiveRoot ζ N) (γ : FundamentalGroup (Base V) t) : Prop :=
  ∃ w : L, (∀ s : RootSheets N (values e), s.val.1 = w → powerAction g e γ s = rotate hζ (values e) s) ∧
    (∀ s : RootSheets N (values e), s.val.1 ≠ w → powerAction g e γ s = s) ∧
    ∀ s u : RootSheets N (values e), s.val.1 = w → u.val.1 = w → ∃ k : ℕ, k < N ∧ (powerAction g e γ ^ k) s = u

theorem rotation [NeZero N] (h : Regular f 1 V d) (hz : AvoidZero f 1 V)
    (g : Regular (power f N) (power 1 N) V m) (e : L ≃ Fiber f 1 V t)
    (hζ : IsPrimitiveRoot ζ N) (γ : FundamentalGroup (Base V) t)
    (hh : ∀ y, h.covering.monodromyPerm t γ y = y)
    (ho : Only (fun s => s.val.1) (powerAction g e) γ)
    (he : ∃ s, powerAction g e γ s = rotate hζ (values e) s) :
    Rotation g e hζ γ := by
  obtain ⟨s,hs⟩ := he
  have ht := all_rotations hζ (values_ne hz e) (deck_commutes g hζ e γ) hs
  refine ⟨s.val.1,ht,?_,?_⟩
  · intro u hu
    obtain ⟨w,hw⟩ := ho
    by_cases hn : 1 < N
    · have hws : s.val.1 = w := by
        by_contra hne
        have hf := (hw s hne).symm.trans hs
        have h2 : s.val.2 = ζ * s.val.2 := congrArg (fun y => y.val.2) hf
        have hnz : s.val.2 ≠ 0 := by
          intro hh'
          exact values_ne hz e s.val.1 (s.property.symm.trans (by rw [hh',zero_pow (NeZero.ne N)]))
        exact hζ.ne_one hn (mul_right_cancel₀ hnz (h2.symm.trans (one_mul _).symm))
      exact hw u (fun h => hu (h.trans hws.symm))
    · have h1 : N = 1 := by have := NeZero.pos N; omega
      have hi : (powerAction g e γ u).val.1 = u.val.1 := by
        rw [power_over h g e γ w w (by intro i; rw [hh,swap_self]; rfl),swap_self]; rfl
      have h2 : (powerAction g e γ u).val.2 ^ N = u.val.2 ^ N :=
        (powerAction g e γ u).property.trans ((congrArg (values e) hi).trans u.property.symm)
      exact Subtype.ext (Prod.ext hi (by simpa [h1] using h2))
  · intro u z hu hz'
    obtain ⟨k,hk,he'⟩ := rotate_orbit hζ (values_ne hz e) u z (hz'.trans hu.symm)
    have hp (r : ℕ) : (powerAction g e γ ^ r) u = (rotate hζ (values e) ^ r) u ∧
        ((rotate hζ (values e) ^ r) u).val.1 = s.val.1 := by
      induction r with
      | zero => simp [hu]
      | succ r ih =>
        rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ih.1]
        exact ⟨ht _ ih.2,ih.2⟩
    exact ⟨k,hk,(hp k).1.trans he'.symm⟩

theorem free_rotation [NeZero N] (hf : f.natDegree = d) (h : Critical.Free f)
    (hv : v.val = f.eval 0) (hr : Regular f 1 V d)
    (g : Regular (power f N) (power 1 N) V m) (e : L ≃ Fiber f 1 V t) :
    Near v (Rotation g e (Complex.isPrimitiveRoot_exp N (NeZero.ne N))) := by
  have hd : f.derivative.eval 0 ≠ 0 := fun he => h.2 0 he rfl
  have hz : AvoidZero f 1 V := polynomial_avoid (hv ▸ v.property)
  have hb : Unbranched f 1 d v.val := by rw [hv]; exact poly_other hf h.2
  obtain ⟨δ,hδ,hu⟩ := hb.single hr (powerTower g) e 0 (by simp [hv])
    (fun _ _ => power_ordinary (NeZero.pos N) hz)
  obtain ⟨ε,hε,ha⟩ := zero_arc hd hv (NeZero.pos N)
  refine ⟨min δ ε,lt_min hδ hε,?_⟩
  intro b hsmall
  obtain ⟨ho,hh⟩ := hu b (lt_min_iff.mp hsmall).1
  obtain ⟨A,hA,hz'⟩ := ha b.radius (lt_min_iff.mp hsmall).2
  rw [rootTurn_one] at hz'
  exact rotation hr hz g e _ b.cls hh
    (ho.relabel (powerSheets N e) _ (fun _ => rfl))
    (rotated_sheet _ g e b A hA hz')

end RPH.LocalPermutation
