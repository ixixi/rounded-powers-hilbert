-- Modified for RPH, Lean 4.35.0 and mathlib 56a00585. See the vendor README.
module

public import Mathlib.Topology.Homotopy.LocallyContractible
public import StableAdams.AlgebraicGeometry.Analytification.SimplicialScheme.SingularBisimplicialSet
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.Topology.Homotopy.StronglyLocallyContractible
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Local contractibility of complex points from polynomial zero loci
-/

noncomputable section

open CategoryTheory AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories Topology TopCat

namespace StableAdams.ConnectiveComplexKTheory.SingularLocal

/-- The zero locus of a set of complex polynomials in `n` variables. -/
def cZero {n : ℕ} (S : Set (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}

/-- **Complex algebraic sets are strongly locally contractible** (the singular local input). -/
def ComplexAlgSLC : Prop :=
  ∀ (n : ℕ) (S : Set (MvPolynomial (Fin n) ℂ)), StronglyLocallyContractibleSpace (cZero S)

section scheme

variable {X : Scheme.{0}} (s : X ⟶ SpecC)

/-- **Analytic points of a locally finite-type complex scheme are strongly locally contractible**,
given strong local contractibility of complex algebraic sets. -/
theorem slc_Pt_of_complexAlgSLC (h : ComplexAlgSLC) [LocallyOfFiniteType s] :
    StronglyLocallyContractibleSpace (Pt s) := by
  refine StableAdams.EtaleHomotopyType.Artin.slc_of_local fun x => ?_
  obtain ⟨U, hU, φ, rfl⟩ := exists_chart s x
  letI := secAlg s U
  obtain ⟨n, q, -, -, -, ⟨e⟩⟩ := analytic_chart_of_locallyOfFiniteType s hU
  have he := isOpenEmbedding_chart s hU
  haveI : StronglyLocallyContractibleSpace (AffPt.zeroLocus q) := h n (RingHom.ker q)
  exact ⟨Set.range (chart s hU), he.isOpen_range, ⟨φ, rfl⟩,
    StableAdams.EtaleHomotopyType.Artin.Homeomorph.stronglyLocallyContractibleSpace' e⟩

end scheme

end StableAdams.ConnectiveComplexKTheory.SingularLocal
