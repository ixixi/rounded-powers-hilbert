module

public import RPH.LocalPermutationFree

@[expose] public section


/-! Conjugating the positive local rotation gives a cycle on each specified
block, still fixing every other block. -/
noncomputable section
open Polynomial Equiv RPH.RationalCover RPH.LabelTransport
open RPH.Meridian (Based)
open scoped Classical
namespace RPH.LocalPermutation

variable {V : Finset ℂ} {v : ↥V} {t : Base V} {N d m : ℕ} {f : ℂ[X]}
    {L : Type*} {ζ : ℂ}

theorem power_base (h : Regular f 1 V d) (g : Regular (power f N) (power 1 N) V m)
    (e : L ≃ Fiber f 1 V t) (γ : FundamentalGroup (Base V) t) (s : RootSheets N (values e)) :
    e ((powerAction g e γ s).val.1) = h.covering.monodromyPerm t γ (e s.val.1) := by
  obtain ⟨z,rfl⟩ := (powerSheets N e).surjective s
  change e (((powerSheets N e).permCongr _ (powerSheets N e z)).val.1) = _
  rw [permCongr_apply,symm_apply_apply]
  change e (e.symm (raiseFiber N (g.covering.monodromyPerm t γ z))) = h.covering.monodromyPerm t γ (e (e.symm (raiseFiber N z)))
  rw [apply_symm_apply,apply_symm_apply,raise_transport h g]

theorem conjugate [NeZero N] (h : Regular f 1 V d)
    (g : Regular (power f N) (power 1 N) V m)
    (e : L ≃ Fiber f 1 V t) (hζ : IsPrimitiveRoot ζ N) (γ : FundamentalGroup (Base V) t)
    (hr : Rotation g e hζ γ) (i : L) :
    ∃ α : FundamentalGroup (Base V) t,
      let β := α * γ * α⁻¹
      (∀ s : RootSheets N (values e), s.val.1 = i → powerAction g e β s = rotate hζ (values e) s) ∧
      (∀ s : RootSheets N (values e), s.val.1 ≠ i → powerAction g e β s = s) ∧
      ∀ s u : RootSheets N (values e), s.val.1 = i → u.val.1 = i →
        ∃ k : ℕ, k < N ∧ (powerAction g e β ^ k) s = u := by
  obtain ⟨w,hw,ho,hc⟩ := hr
  obtain ⟨_,⟨α,rfl⟩,hα⟩ := h.transitive t (e w) (e i)
  let P := powerAction g e
  have H (s : RootSheets N (values e)) : (P α⁻¹ s).val.1 = w ↔ s.val.1 = i := by
    rw [← e.injective.eq_iff,power_base h g,map_inv]
    change (h.covering.monodromyPerm t α).symm _ = _ ↔ _
    rw [Equiv.symm_apply_eq,hα,e.injective.eq_iff]
  have cancel (z) : P α ((P α)⁻¹ z) = z := (P α).apply_symm_apply z
  refine ⟨α,?_,?_,?_⟩
  · intro s hs
    change P (α * γ * α⁻¹) s = _
    rw [map_mul,map_mul,Perm.mul_apply,Perm.mul_apply,hw _ ((H s).mpr hs)]
    have hd : Commute (P α) (rotate hζ (values e)) := deck_commutes g hζ e α
    rw [← Perm.mul_apply,hd.eq,Perm.mul_apply,map_inv,cancel]
  · intro s hs
    change P (α * γ * α⁻¹) s = _
    rw [map_mul,map_mul,Perm.mul_apply,Perm.mul_apply,ho _ (mt (H s).mp hs),
      map_inv,cancel]
  · intro s u hs hu
    obtain ⟨k,hk,he⟩ := hc _ _ ((H s).mpr hs) ((H u).mpr hu)
    refine ⟨k,hk,?_⟩
    change (P (α * γ * α⁻¹) ^ k) s = u
    rw [map_mul,map_mul,map_inv,conj_pow,Perm.mul_apply,Perm.mul_apply,
      ← map_inv,he,map_inv,cancel]

theorem independent [NeZero N] [DecidableEq L] (hf : f.natDegree = d)
    (h : Critical.Free f) (hv : v.val = f.eval 0) (hr : Regular f 1 V d)
    (g : Regular (power f N) (power 1 N) V m) (e : L ≃ Fiber f 1 V t) :
    Near v (fun γ => ∀ i : L, ∃ α : FundamentalGroup (Base V) t,
      let β := α * γ * α⁻¹
      (∀ s : RootSheets N (values e), s.val.1 = i →
        powerAction g e β s = rotate (Complex.isPrimitiveRoot_exp N (NeZero.ne N)) (values e) s) ∧
      (∀ s : RootSheets N (values e), s.val.1 ≠ i → powerAction g e β s = s) ∧
      ∀ s u : RootSheets N (values e), s.val.1 = i → u.val.1 = i →
        ∃ k : ℕ, k < N ∧ (powerAction g e β ^ k) s = u) := by
  obtain ⟨δ,hδ,hh⟩ := free_rotation hf h hv hr g e
  exact ⟨δ,hδ,fun b hb => conjugate hr g e _ b.cls (hh b hb)⟩

end RPH.LocalPermutation
