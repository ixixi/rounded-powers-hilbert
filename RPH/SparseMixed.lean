module

public import RPH.SparseMixedMap
public import RPH.SparseMixedRows

@[expose] public section


/-! Regularity for mixed positive and negative powers and for product-one families. -/
noncomputable section
open scoped Classical
open Finset
namespace RPH.Sparse
open Coordinate
variable {s d J : ℕ}

theorem mixed (N : ℕ) (hn : 0 < N) (A B : Fin J → Fin s → Fin d → ℂ) (hd : d < s)
    (hf : rI (mixedV A B) univ = d)
    (hr : ∀ S : Finset (Fin s), S ≠ univ → S.card + d < s + rI (mixedV A B) S) :
    RegularMap (fun a => ∑ i, ∑ j, (algebraMap ℂ (F s) (A j i a) * coord i ^ (N*(j.val+1)) +
      algebraMap ℂ (F s) (B j i a) * (coord i)⁻¹ ^ (N*(j.val+1)))) := by
  obtain ⟨ha,hc⟩ := mixed_rows N hn A B hd hf hr
  rw [← field_mixed_rows]
  exact field_regular _ ha hc

theorem fixed (N : ℕ) (hn : 0 < N) (A : Fin J → (Fin s ⊕ Unit) → Fin d → ℂ) (hd : d < s)
    (hf : rI (fixedV A) univ = d)
    (hr : ∀ S : Finset (Fin s ⊕ Unit), S ≠ univ → S.card + d < s+1 + rI (fixedV A) S) :
    RegularMap (fun a => ∑ i, ∑ j, algebraMap ℂ (F s) (A j i a) *
      Sum.elim coord (fun _ => (∏ i : Fin s, coord i)⁻¹) i ^ (N*(j.val+1))) := by
  obtain ⟨ha,hc⟩ := fixed_rows N hn A hd hf hr
  rw [← field_fixed_rows]
  exact field_regular _ ha hc

end RPH.Sparse
