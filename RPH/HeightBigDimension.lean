module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section


/-! A chain of primes of length n supplies n independent elements.
Only this direction of the dimension comparison is needed. -/
noncomputable section
open scoped Classical
namespace RPH.ModelHeight
namespace Dimension

variable {K A B Ω I : Type} [Field K] [CommRing A] [CommRing B] [Field Ω]
    [Algebra K A] [Algebra K B] [Algebra K Ω]

theorem independent_step [IsDomain A] (f : A →ₐ[K] B) (u : I → A)
    (h : AlgebraicIndependent K (f ∘ u)) (a : A) (ha : a ≠ 0) (hfa : f a = 0) :
    AlgebraicIndependent K (fun o : Option I => o.elim a u) := by
  apply ((h.of_comp f).option_iff_transcendental a).mpr
  intro h'
  obtain ⟨r,hr,s,hs⟩ := h'.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero ha)
  have hfr : f r = 0 := by
    change (r : A) = a*s at hs
    rw [hs,map_mul,hfa,zero_mul]
  have hmem : (r : A) ∈ (MvPolynomial.aeval u : MvPolynomial I K →ₐ[K] A).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact r.property
  obtain ⟨p,hp⟩ := hmem
  change MvPolynomial.aeval u p = (r : A) at hp
  rw [← hp,MvPolynomial.comp_aeval_apply] at hfr
  have hp' : p = 0 := (algebraicIndependent_iff_injective_aeval.mp h)
    (hfr.trans (map_zero _).symm)
  exact hr (Subtype.ext (hp.symm.trans ((congrArg _ hp').trans (map_zero _))))

theorem independent_chain (K : Type) [Field K] [Algebra K A]
    (p : LTSeries (PrimeSpectrum A)) :
    ∃ (I : Type) (_ : Fintype I) (u : I → A),
      Fintype.card I = p.length ∧
      AlgebraicIndependent K ((Ideal.Quotient.mkₐ K p.head.asIdeal) ∘ u) := by
  induction p using RelSeries.inductionOn with
  | singleton x =>
    refine ⟨Empty,inferInstance,Empty.elim,rfl,?_⟩
    exact algebraicIndependent_empty_type_iff.mpr (algebraMap K _).injective
  | cons p x hx ih =>
    obtain ⟨I,hI,u,hi,hu⟩ := ih
    change x.asIdeal < p.head.asIdeal at hx
    obtain ⟨r,hr,hr'⟩ := IsConcreteLE.exists_of_lt hx
    refine ⟨Option I,inferInstance,fun o => o.elim r u,by simp [hi],?_⟩
    let g := Ideal.Quotient.mkₐ K x.asIdeal
    let f := Ideal.Quotient.factorₐ K hx.le
    have h : AlgebraicIndependent K (f ∘ (g ∘ u)) := hu
    have h' := independent_step f (g ∘ u) h (g r)
      (fun e => hr' (Ideal.Quotient.eq_zero_iff_mem.mp e))
      (Ideal.Quotient.eq_zero_iff_mem.mpr hr)
    rw [RelSeries.head_cons]
    convert h' using 1
    funext o
    cases o <;> rfl

theorem ring_le (f : A →ₐ[K] Ω) (hf : Function.Injective f)
    {d : ℕ} (hd : Algebra.trdeg K Ω ≤ d) : ringKrullDim A ≤ d := by
  rw [ringKrullDim,Order.krullDim]
  refine iSup_le fun p => ?_
  obtain ⟨I,hI,u,hi,hu⟩ := independent_chain K p
  have h := (((hu.of_comp (Ideal.Quotient.mkₐ K p.head.asIdeal)).map' hf).cardinalMk_le_trdeg).trans hd
  rw [Cardinal.mk_fintype, hi] at h
  exact_mod_cast h

end Dimension
end RPH.ModelHeight
