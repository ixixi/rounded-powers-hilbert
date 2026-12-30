module

public import RPH.CenterNonzero

@[expose] public section


/-! Preservation of all permutation images for general centres follows
from the irreducible monic factor test. -/
noncomputable section
open Polynomial Filter
namespace RPH
variable {k : ℕ} {a : ℕ → Fin k → ℝ}

theorem uniform_from_resolventsAt {a : ℕ → Fin k → ℝ} (hreg : RegularSpecializationsAt a)
    (hroot : RootExclusionAt a) (hr : ∀ B D, 1 ≤ B → 1 ≤ D → ResolventConstruction k B D) :
    UniformAt a := by
  intro B D hB hD
  obtain ⟨D',hD',C,hC,hres⟩ := hr B D hB hD
  obtain ⟨η,hη,hreg⟩ := hreg B D hB hD
  obtain ⟨δ,hδ,hroot⟩ := hroot B D' hB hD'
  have hc : 0 < C := by linarith
  let t := δ/2/C
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((hreg.and hroot).and (eventual_linear_bound C (half_pos hδ)))
  refine ⟨min η t, lt_min hη ht, max N 1, le_max_right _ _, ?_⟩
  intro m hm z K fld num F hf hcost
  obtain ⟨⟨hg,hn⟩, hlin⟩ := hN m ((le_max_left _ _).trans hm)
  obtain ⟨hdeg,hsep⟩ := hg z K F hf (hcost.trans (mul_le_mul_of_nonneg_right
    (min_le_left _ _) (Nat.cast_nonneg _)))
  refine ⟨hdeg,hsep,?_⟩
  by_contra hd
  obtain ⟨e,hi,hdet⟩ := hres z K F hf hdeg hsep
  obtain ⟨R,hR,hmR,hheight,hh⟩ := hdet (specialImage e).ncard
    ((Set.ncard_pos).mpr ⟨1,special_one e⟩) (Set.ncard_le_ncard hi)
  obtain ⟨hno,y,hy⟩ := resolvent_of_drop e hi hd hh
  apply hn z K R hR hmR hno _ y hy
  have hsmall := hcost.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
  have hu := mul_le_mul_of_nonneg_left hsmall hc.le
  rw [← mul_assoc, show C * t = δ/2 from mul_div_cancel₀ _ hc.ne'] at hu
  have h₁ := mul_le_mul_of_nonneg_right hC (logDisc_nonneg K)
  have h₂ := mul_le_mul_of_nonneg_right hC (logErrorAt_nonneg a m z)
  unfold costAt at *
  linarith

theorem uniform_iff_irreducibleAt : UniformAt a ↔ IrreducibleRootsAt a := by
  refine ⟨irreducible_of_uniformAt,fun h => ?_⟩
  have hr := Conjugate.root_exclusionAt (rational_of_irreducibleAt h)
    Conjugate.small_basis (fun B D _ _ => Trace.product_size k B D)
  have hn := Bounds.nonvanishingAt hr
  exact uniform_from_resolventsAt
    (regular_of_nonzeroAt hn (fun B D _ _ => Bounds.resultant_bounds k B D))
    hr (fun B D _ _ => resolvent_construction k B D)

end RPH
