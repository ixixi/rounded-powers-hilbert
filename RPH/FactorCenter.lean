module

public import RPH.FactorCenterNonzero
public import RPH.FactorAdditive
public import RPH.ParameterRational
public import RPH.HeightBoundApply
public import RPH.Split

@[expose] public section


/-! The proof of uniform specialization by conjugates for Laurent
centres. The trace argument uses the volume estimate for a short
basis and the additive bound from the local norms of monic factors. -/
noncomputable section
open Polynomial Filter
namespace RPH

theorem BasisVolume.reductionAt {k : ℕ} {a : ℕ → Fin k → ℝ}
    (h : Conjugate.RationalRootsAt a) : RootExclusionAt a :=
  Conjugate.root_exclusionAt h BasisVolume.small_basis
    (fun B D _ _ => Trace.product_size k B D)

namespace Factor
open Series
variable {k : ℕ} {a : ℕ → Fin k → ℝ} {K : Type} [Field K] [NumberField K]

theorem rational_rootsAt (h : IrreducibleRootsAt a) : Conjugate.RationalRootsAt a := by
  intro D hD
  obtain ⟨C,_,hb⟩ := monic_height_add k D
  obtain ⟨η,hη,hN⟩ := h D hD
  refine ⟨η/2,half_pos hη,?_⟩
  filter_upwards [hN,eventual_linear_bound C (half_pos hη)] with m hm hlin
  intro z Q _ hd hq _ hn hc y hy
  obtain ⟨P,hp,hdiv,hi,hy'⟩ := irreducible_at_root hq hy
  apply hm z P (eligible hp hdiv hn hy') ((dvd_degree hq.ne_zero hdiv).trans hd) hi _ y hy'
  linarith [hb Q P hq hp hdiv hd]

theorem root_exclusionAt (h : IrreducibleRootsAt a) : RootExclusionAt a :=
  BasisVolume.reductionAt (rational_rootsAt h)

theorem uniform_of_irreducibleAt (f : LocalFrame a K) (hg : f.Good)
    (h : IrreducibleRootsAt a) : UniformAt a :=
  uniform_from_resolventsAt
    (regular_of_nonzeroAt (nonzeroAt f hg) (fun B D _ _ => Bounds.resultant_bounds k B D))
    (root_exclusionAt h) (fun B D _ _ => resolvent_construction k B D)

theorem uniformAt (f : LocalFrame a K) (hg : f.Good) (hp : Purity f.s)
    (hb : PoleBoundAt f) (hs : EtaleSplits f.s) : UniformAt a :=
  uniform_of_irreducibleAt f hg
    (ParameterRational.irreducible_roots f (Specialization.fixed K) hg
      (RegularConstants.regular_after_power f) (liftAt f (Specialization.fixed K) hp hb) hs)

end Factor

namespace Main
open Series ModelHeight VojtaUse

theorem by_conjugatesAt (hp : BranchPurity) (hc : Splitting.Comparison)
    (hs : OAI.NumberTheory.Vojta.Setup) (hv : Truncated) (hr : LogForm.RegularFactorial)
    {k : ℕ} {K : Type} [Field K] [NumberField K] {a : ℕ → Fin k → ℝ}
    (f : LocalFrame a K) (hg : f.Good) : UniformAt a :=
  Factor.uniformAt f hg (purity_of_branch hp _) (pole_bound_three_heights f hs hv hp hr)
    (Splitting.etale_splits hc)

end Main
end RPH
