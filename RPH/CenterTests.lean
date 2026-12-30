module

public import RPH.CenterUniform

@[expose] public section


/-! The three root tests for general centers. -/
noncomputable section
open Polynomial Filter
namespace RPH
open Conjugate
variable {k : ℕ} {a : ℕ → Fin k → ℝ}

theorem uniform_iff_root_exclusionAt : UniformAt a ↔ RootExclusionAt a := by
  constructor
  · intro h B D hB hD
    obtain ⟨η,hη,N,_,hN⟩ := h B D hB hD
    refine ⟨η,hη,?_⟩
    filter_upwards [eventually_ge_atTop N] with m hm
    intro z K fld num F hf hmon hn hc y hy
    obtain ⟨_,_,hs⟩ := hN m hm z K F hf hc
    obtain ⟨x,hx⟩ := hs.root_lifts (hmon.map _).ne_zero y hy
    exact hn x hx
  · intro h
    exact uniform_from_resolventsAt
      (regular_of_nonzeroAt (Bounds.nonvanishingAt h) (fun B D _ _ => Bounds.resultant_bounds k B D))
      h (fun B D _ _ => resolvent_construction k B D)

theorem uniform_iff_rationalAt : UniformAt a ↔ RationalRootsAt a :=
  ⟨fun hu => rational_of_irreducibleAt (irreducible_of_uniformAt hu),
    fun h => uniform_iff_root_exclusionAt.mpr (root_exclusionAt h small_basis
      (fun B D _ _ => Trace.product_size k B D))⟩

end RPH
