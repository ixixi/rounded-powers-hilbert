module

public import RPH.PureBranch
public import Pcf.Stacks.Purity.Tag0BMA

@[expose] public section


/-! The affine form of Zariski–Nagata purity (Stacks Tag 0BMB).
The PCF theorem indexes the points by the prime spectrum and uses heights. -/
namespace RPH.Series

/-- Supply the local purity theorem over arbitrary Noetherian finite-type pairs. -/
theorem branchPurity : BranchPurity := by
  intro R D _ _ _ _ _ _ q hq hdom hnorm hreg hqf hdim hpos hunram
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height q,
    IsLocalization.AtPrime.ringKrullDim_eq_height (q.under R)] at hdim
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height q] at hpos
  refine Pcf.Stacks.zariskiNagataPurity R D inferInstance inferInstance inferInstance
    ⟨q, hq⟩ ⟨hdom, hnorm, hreg, hqf, ?_, ?_, ?_⟩
  · exact_mod_cast hdim
  · exact_mod_cast hpos
  · intro w hw hw1
    apply hunram w.asIdeal ((PrimeSpectrum.le_iff_specializes w ⟨q, hq⟩).mpr hw)
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height w.asIdeal, hw1]
    rfl

end RPH.Series
