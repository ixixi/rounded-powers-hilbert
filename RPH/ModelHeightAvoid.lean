module

public import RPH.ModelHeightArithmetic
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.PullbackCarrier

@[expose] public section


/-! An open cover of the interior on the generic fibre works over
a principal open of the arithmetic base. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open Topology TopologicalSpace
open scoped Classical nonZeroDivisors
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

theorem constructible_stable {R : Type} [CommRing R] [IsDomain R] (g : PrimeSpectrum R)
    (hg : ∀ z : R, z ∉ g.asIdeal ↔ z ≠ 0)
    (B : Set (PrimeSpectrum R)) (hB : IsConstructible B) :
    ∃ z : R, z ≠ 0 ∧ ∀ p : PrimeSpectrum R, z ∉ p.asIdeal → (p ∈ B ↔ g ∈ B) := by
  induction hB using IsConstructible.empty_union_induction with
  | open_retrocompact U ho _ =>
    by_cases h : U.Nonempty
    · obtain ⟨p,hp⟩ := h
      obtain ⟨_,⟨z,rfl⟩,hz,hU⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp ho p hp
      have hn : z ≠ 0 := fun e => (PrimeSpectrum.mem_basicOpen z p).mp hz (e ▸ p.asIdeal.zero_mem)
      exact ⟨z,hn,fun p h => iff_of_true (hU h) (hU ((hg z).mpr hn))⟩
    · exact ⟨1,one_ne_zero,fun p _ => iff_of_false (fun hp => h ⟨p,hp⟩) (fun hp => h ⟨g,hp⟩)⟩
  | union s hs t ht ih jh =>
    obtain ⟨z,hz,h⟩ := ih
    obtain ⟨w,hw,h'⟩ := jh
    refine ⟨z*w,mul_ne_zero hz hw,fun p hp => ?_⟩
    exact or_congr (h p (fun x => hp (p.asIdeal.mul_mem_right _ x)))
      (h' p (fun x => hp (p.asIdeal.mul_mem_left _ x)))
  | compl s hs ih =>
    obtain ⟨z,hz,h⟩ := ih
    exact ⟨z,hz,fun p hp => not_congr (h p hp)⟩

namespace Arithmetic
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} {π : X ⟶ sp K}
    (M : Arithmetic π)

theorem preimmersion : IsPreimmersion M.j := by
  have : IsPreimmersion (spMap (algebraMap (𝓞 K) K)) :=
    IsPreimmersion.of_isLocalization (𝓞 K)⁰
  rw [← M.genericFibre.isoPullback_hom_fst]
  infer_instance

theorem avoid (U W : Set M.Y) (hU : IsOpen U) (hW : IsOpen W)
    (h : ∀ x : X, M.j x ∈ U → M.j x ∈ W) :
    ∃ c : 𝓞 K, c ≠ 0 ∧ ∀ y ∈ U,
      c ∉ (show PrimeSpectrum (𝓞 K) from M.base y).asIdeal → y ∈ W := by
  have : IsProper M.base := M.proper
  have : AlgebraicGeometry.IsNoetherian M.Y :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian M.base
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace M.base }
  have hc := M.base.isConstructible_image (((NoetherianSpace.isCompact U).isConstructible hU).sdiff
    ((NoetherianSpace.isCompact W).isConstructible hW))
  let y₀ := IsLocalRing.closedPoint K
  let g : PrimeSpectrum (𝓞 K) := spMap (algebraMap (𝓞 K) K) y₀
  have hg (z : 𝓞 K) : z ∉ g.asIdeal ↔ z ≠ 0 := by
    change algebraMap (𝓞 K) K z ∉ IsLocalRing.maximalIdeal K ↔ z ≠ 0
    change ¬ ¬ IsUnit (algebraMap (𝓞 K) K z) ↔ z ≠ 0
    rw [not_not,isUnit_iff_ne_zero]
    exact map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)
  obtain ⟨c,hc₀,hc'⟩ := constructible_stable g hg _ hc
  refine ⟨c,hc₀,fun y hy hcy => ?_⟩
  by_contra hn
  obtain ⟨t,ht,he⟩ := (hc' (M.base y) hcy).mp ⟨y,⟨hy,hn⟩,rfl⟩
  obtain ⟨x,hx,_⟩ := Scheme.exists_preimage_of_isPullback M.genericFibre t y₀ he
  obtain ⟨ht,hn⟩ := ht
  exact hn (by rw [← hx]; exact h _ (hx.symm ▸ ht))

end Arithmetic
end RPH.ModelHeight
