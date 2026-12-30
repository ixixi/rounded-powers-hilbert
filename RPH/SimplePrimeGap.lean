module

public import RPH.SimplePrimeFull
public import RPH.Applications

@[expose] public section


/-! The polynomial for the gap of two consecutive powers. -/
noncomputable section
open NumberField Filter RPH.Series MvPolynomial

namespace RPH.SimplePrime

def gapPoly : MvPolynomial (Fin 2) ℤ := X 1 - X 0 ^ 2

theorem gapPoly_squarefree (K : Type) [Field K] [NumberField K] :
    Squarefree (MvPolynomial.map (algebraMap ℤ K) gapPoly) := by
  have he : pderiv 1 (MvPolynomial.map (algebraMap ℤ K) gapPoly) = 1 := by
    simp [gapPoly,pow_two,pderiv_X]
  intro a ha
  obtain ⟨r,hr⟩ := ha
  apply isUnit_of_dvd_one
  rw [← he,hr,pderiv_mul,pderiv_mul]
  exact ⟨pderiv 1 a * r + pderiv 1 a * r + a * pderiv 1 r,by ring⟩

theorem gapPoly_eval (x : ℝ) (m : ℕ) :
    MvPolynomial.eval (floorSeq (consecutive x 2) m) gapPoly = Applications.gap x m := by
  simp [gapPoly,Applications.gap,floorSeq,consecutive,← pow_mul]

end RPH.SimplePrime
