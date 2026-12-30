module

public import RPH.OrderedFamilyBasic
public import RPH.OrderedOpen

@[expose] public section


/-! A geometric generic fibre detects nontrivial clopen subsets of the
ordered finite étale cover. -/
noncomputable section
open TensorProduct
namespace RPH.Ordered.Family
variable {D C K : Type} [CommRing D] [CommRing C] [Algebra D C]
  [Module.Finite D C] [Algebra.Etale D C] [Field K] [IsAlgClosed K] {φ : D →+* K}

/-- Each nonzero idempotent is one at some point above the given embedding. -/
theorem exists_fiber_idempotent_one (hφ : Function.Injective φ)
    {e : C} (he : IsIdempotentElem e) (hne : e ≠ 0) :
    ∃ f : Fiber C φ, f.val e = 1 := by
  let _ := φ.toAlgebra
  let j : C →ₐ[D] K ⊗[D] C := Algebra.TensorProduct.includeRight
  have hj : Function.Injective j :=
    Algebra.TensorProduct.includeRight_injective (R := D) (A := K) hφ
  have hu : 1 - j e ∈ nonunits (K ⊗[D] C) := by
    intro h
    apply (map_ne_zero_iff j hj).mpr hne
    apply h.mul_right_cancel
    rw [mul_sub,mul_one,← map_mul,he.eq,sub_self,zero_mul]
  obtain ⟨m,hm,hem⟩ := exists_max_ideal_of_mem_nonunits hu
  let g : (K ⊗[D] C) ⧸ m →ₐ[K] K := IsAlgClosed.lift
  let u := g.comp (Ideal.Quotient.mkₐ K m)
  let f := (u.restrictScalars D).comp j
  refine ⟨⟨f.toRingHom,RingHom.ext f.commutes⟩,?_⟩
  have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hem
  rw [map_sub,map_one,sub_eq_zero] at hz
  exact (congrArg g hz.symm).trans (map_one g)

/-- If all points of one geometric generic fibre agree on the idempotents,
the entire finite étale cover is connected. -/
theorem connectedSpace_of_fiber_idempotents [Nontrivial C] (hφ : Function.Injective φ)
    (h : ∀ (f g : Fiber C φ) (e : C), IsIdempotentElem e → f.val e = g.val e) :
    ConnectedSpace (PrimeSpectrum C) := by
  refine connectedSpace_iff_clopen.mpr ⟨inferInstance,?_⟩
  intro s hs
  obtain ⟨e,he,rfl⟩ := PrimeSpectrum.isClopen_iff.mp hs
  by_cases h0 : e = 0
  · left
    simp [h0]
  right
  suffices e = 1 by simp [this]
  by_contra h1
  obtain ⟨f,hf⟩ := exists_fiber_idempotent_one hφ he h0
  obtain ⟨g,hg⟩ := exists_fiber_idempotent_one hφ he.one_sub (sub_ne_zero.mpr (Ne.symm h1))
  rw [map_sub,map_one,← h f g e he,hf,sub_self] at hg
  exact zero_ne_one hg

end RPH.Ordered.Family
