module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section


/-!
Definitions of the moving specialization problem. Number fields vary after
both uniform constants have been chosen. The absolute Galois actions are
compared via the images of *all* their permutations on the root sets.
-/
noncomputable section
open Polynomial Filter
namespace RPH
variable {k : ℕ}

def floorSeq (a : Fin k → ℝ) (m : ℕ) (i : Fin k) : ℤ := ⌊a i ^ m⌋

def consecutive (X : ℝ) (k : ℕ) (i : Fin k) : ℝ := X ^ (i.val + 1)

theorem floorSeq_consecutive (X : ℝ) (k m : ℕ) (i : Fin k) :
    floorSeq (consecutive X k) m i = ⌊X ^ ((i.val + 1) * m)⌋ := by
  rw [floorSeq, consecutive, pow_mul]

def BoundedRounding (a : Fin k → ℝ) (z : ℕ → Fin k → ℤ) : Prop :=
  ∃ C : ℝ, ∀ m i, |(z m i : ℝ) - a i ^ m| ≤ C

theorem boundedRounding_floor (a : Fin k → ℝ) : BoundedRounding a (floorSeq a) := by
  refine ⟨1, fun m i => ?_⟩
  rw [floorSeq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  exact le_of_lt (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _))

/-- A dummy entry 1 handles a zero-dimensional tuple as well. -/
def errorSize (a : Fin k → ℝ) (m : ℕ) (z : Fin k → ℤ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun j : Option (Fin k) => j.elim 1 (fun i => |(z i : ℝ) - a i ^ m|))

def logError (a : Fin k → ℝ) (m : ℕ) (z : Fin k → ℤ) : ℝ :=
  Real.log (errorSize a m z)

theorem one_le_errorSize (a : Fin k → ℝ) (m : ℕ) (z : Fin k → ℤ) :
    1 ≤ errorSize a m z :=
  Finset.le_sup' (fun j : Option (Fin k) => j.elim 1 (fun i => |(z i : ℝ) - a i ^ m|))
    (Finset.mem_univ none)

theorem logError_nonneg (a : Fin k → ℝ) (m : ℕ) (z : Fin k → ℤ) :
    0 ≤ logError a m z := Real.log_nonneg (one_le_errorSize _ _ _)

theorem BoundedRounding.logError_le {a : Fin k → ℝ} {z : ℕ → Fin k → ℤ}
    (hz : BoundedRounding a z) : ∃ C : ℝ, ∀ m, logError a m (z m) ≤ C := by
  obtain ⟨c, hc⟩ := hz
  refine ⟨Real.log (max 1 c), fun m => Real.log_le_log
    (lt_of_lt_of_le zero_lt_one (one_le_errorSize _ _ _)) ?_⟩
  apply Finset.sup'_le
  rintro (_ | i) _
  · exact le_max_left _ _
  · exact le_trans (hc m i) (le_max_right _ _)

abbrev Params (k : ℕ) (K : Type) [Field K] := MvPolynomial (Fin k) K
abbrev Family (k : ℕ) (K : Type) [Field K] := Polynomial (Params k K)
abbrev Functions (k : ℕ) (K : Type) [Field K] := FractionRing (Params k K)
variable {K : Type} [Field K]

def generic (F : Family k K) : Polynomial (Functions k K) :=
  F.map (algebraMap _ _)

def specialize (F : Family k K) (z : Fin k → ℤ) : Polynomial K :=
  F.map (MvPolynomial.eval (fun i => (z i : K)))

theorem generic_degree (F : Family k K) : (generic F).natDegree = F.natDegree :=
  natDegree_map_eq_of_injective (IsFractionRing.injective _ _) _

def totalDegree (F : Family k K) : ℕ :=
  F.support.sup fun n => n + (F.coeff n).totalDegree

/-- Nonzero coefficient positions indexed by the H exponent and Y multi-index. -/
def coeffIndex (F : Family k K) :=
  F.support.sigma fun n => (F.coeff n).support

def coeffTuple (F : Family k K) (i : ↥(coeffIndex F)) : K :=
  (F.coeff i.val.1).coeff i.val.2

def polyHeight [NumberField K] (F : Family k K) : ℝ :=
  Height.logHeight (coeffTuple F) / Module.finrank ℚ K

def logDisc (K : Type) [Field K] [NumberField K] : ℝ :=
  Real.log |(NumberField.discr K : ℝ)| / Module.finrank ℚ K

theorem polyHeight_nonneg [NumberField K] (F : Family k K) : 0 ≤ polyHeight F :=
  div_nonneg (Height.logHeight_nonneg _) (by positivity)

theorem logDisc_nonneg (K : Type) [Field K] [NumberField K] : 0 ≤ logDisc K := by
  apply div_nonneg _ (by positivity)
  apply Real.log_nonneg
  exact_mod_cast (show (1 : ℤ) ≤ |NumberField.discr K| from
    Int.add_one_le_of_lt (abs_pos.mpr (NumberField.discr_ne_zero K)))

abbrev RootSpace (P : Polynomial K) := ↥(P.rootSet (AlgebraicClosure K))

/-- Equality of the two permutation images after relabelling, expressed
elementwise. This accounts for reducible polynomials as well. -/
def SameAction {L : Type} [Field L] (P : Polynomial K) (Q : Polynomial L) : Prop :=
  ∃ e : RootSpace P ≃ RootSpace Q,
    (∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      ∃ τ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L,
      ∀ x : RootSpace P, (e ⟨σ x.val, Polynomial.rootSet_mapsTo σ.toAlgHom x.property⟩).val =
        τ (e x).val) ∧
    (∀ τ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L,
      ∃ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      ∀ x : RootSpace P, (e ⟨σ x.val, Polynomial.rootSet_mapsTo σ.toAlgHom x.property⟩).val =
        τ (e x).val)

def Preserved (F : Family k K) (z : Fin k → ℤ) : Prop :=
  (specialize F z).natDegree = F.natDegree ∧ (specialize F z).Separable ∧
    SameAction (generic F) (specialize F z)

def Admissible [NumberField K] (B D : ℕ) (F : Family k K) : Prop :=
  Module.finrank ℚ K ≤ B ∧ 1 ≤ F.natDegree ∧ F.natDegree ≤ totalDegree F ∧
    totalDegree F ≤ D ∧ (generic F).Separable

def cost [NumberField K] (a : Fin k → ℝ) (m : ℕ) (z : Fin k → ℤ) (F : Family k K) : ℝ :=
  logError a m z + polyHeight F + logDisc K

def Uniform (a : Fin k → ℝ) : Prop :=
  ∀ B D : ℕ, 1 ≤ B → 1 ≤ D → ∃ η : ℝ, 0 < η ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧
    ∀ m : ℕ, m₀ ≤ m → ∀ (z : Fin k → ℤ) (K : Type) [Field K] [NumberField K]
      (F : Family k K), Admissible B D F → cost a m z F ≤ η * m → Preserved F z

end RPH

namespace RPH
theorem logError_floor {k : ℕ} (a : Fin k → ℝ) (m : ℕ) :
    logError a m (floorSeq a m) = 0 := by
  suffices h : errorSize a m (floorSeq a m) = 1 by rw [logError, h, Real.log_one]
  refine le_antisymm ?_ (one_le_errorSize _ _ _)
  apply Finset.sup'_le
  rintro (_ | i) _
  · exact le_rfl
  · change |(⌊a i ^ m⌋ : ℝ) - a i ^ m| ≤ 1
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    exact le_of_lt (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _))
end RPH
