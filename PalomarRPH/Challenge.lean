module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt

/-! # Universal Hilbert sets from rounded algebraic powers

How many distinct powers of the same real algebraic number can one round
simultaneously and still escape every fixed thin set? The answer is independent
of their spacing and of the choice of bounded rounding errors.

The statements here comprise the equivalence and rank formula of Theorem I
and three eventual full Galois group assertions from Sections 9.1 and 9.6.
The threshold below uses the explicit degree formula. All sequences start
at zero, which has no effect on finiteness of visits or eventual statements.
-/

@[expose] public section
noncomputable section
open Polynomial Filter
namespace RPH
variable {k : ℕ}

/-- The vector of bases before taking the common m-th power. -/
def powerTuple (X : ℝ) (D : Fin k → ℕ) : Fin k → ℝ := fun i => X ^ D i

/-- One absolute error bound works for all times and coordinates. -/
def BoundedRounding (a : Fin k → ℝ) (z : ℕ → Fin k → ℤ) : Prop :=
  ∃ C : ℝ, ∀ m i, |(z m i : ℝ) - a i ^ m| ≤ C

namespace Main
open scoped Classical

/-- A real algebraic integer above one with every other conjugate inside the open unit disk. -/
def Pisot (a : ℝ) : Prop :=
  1 < a ∧ IsIntegral ℤ a ∧ ∀ z ∈ (minpoly ℚ a).rootSet ℂ, z ≠ a → ‖z‖ < 1

/-- The closed-disk variant with at least one conjugate on the unit circle. -/
def Salem (a : ℝ) : Prop :=
  1 < a ∧ IsIntegral ℤ a ∧ (∀ z ∈ (minpoly ℚ a).rootSet ℂ, z ≠ a → ‖z‖ ≤ 1) ∧
    ∃ z ∈ (minpoly ℚ a).rootSet ℂ, ‖z‖ = 1

/-- The finite threshold at the exceptional power, distinguishing the Salem, Pisot unit
and Pisot nonunit cases in that order. -/
def threshold_rank (a : ℝ) : ℕ :=
  let d := (minpoly ℚ a).natDegree
  if Salem a then d / 2 else if IsIntegral ℤ a⁻¹ then d - 1 else d

/-- The dimension is strictly below the threshold at the first exceptional power.
When there is no such power the condition holds in every dimension. -/
def below (a : ℝ) (k : ℕ) : Prop :=
  ∀ h, IsLeast {n : ℕ | 0 < n ∧ (Pisot (a^n) ∨ Salem (a^n))} h → k < threshold_rank (a^h)

end Main

/-- The coordinate ring of affine k-space over K. -/
abbrev Params (k : ℕ) (K : Type) [Field K] := MvPolynomial (Fin k) K
/-- A polynomial in one additional variable, with coefficients in the coordinate ring. -/
abbrev Family (k : ℕ) (K : Type) [Field K] := Polynomial (Params k K)
/-- The rational function field in the parameters. -/
abbrev Functions (k : ℕ) (K : Type) [Field K] := FractionRing (Params k K)
variable {K : Type} [Field K]

namespace Covers
open AlgebraicGeometry CategoryTheory Module
local notation "R₀" => Params k K
local notation "T₀" => Functions k K
local notation "B₀" => CommRingCat.of (Params k K)
variable {X : Scheme.{0}} (f : X ⟶ Spec (.of (Params k K)))

/-- The generic point supplies the nonemptiness needed for restriction of global sections. -/
theorem top_inhabited [AlgebraicGeometry.IsIntegral X] : Nonempty (⊤ : X.Opens) :=
  ⟨⟨genericPoint X,trivial⟩⟩

attribute [local instance] top_inhabited

/-- The pullback of coordinate functions along f. -/
def global : R₀ →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso B₀).inv ≫ f.appTop).hom

/-- At the generic point, pullback agrees with the given extension of function fields.
In particular f is dominant, and the degree test below is for this very map. -/
def relative [AlgebraicGeometry.IsIntegral X] [Algebra (Functions k K) X.functionField] : Prop :=
  (X.germToFunctionField ⊤).hom.comp (global f) =
    (algebraMap T₀ X.functionField).comp (algebraMap R₀ T₀)

/-- View integer coordinates in the ground field. -/
def coords (K : Type) [Field K] (z : Fin k → ℤ) : Fin k → K := fun i => z i

/-- Subsets of finite unions of proper closed loci and images of rational points of
integral varieties under dominant generically finite maps of degree at least two. -/
inductive GeometricThin (K : Type) [Field K] : Set (Fin k → K) → Prop
  | closed (I : Ideal (Params k K)) (hi : I ≠ ⊥) :
    GeometricThin K {z | ∀ a ∈ I, MvPolynomial.eval z a = 0}
  | image {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [CompactSpace X]
      (f : X ⟶ Spec (.of (Params k K))) [LocallyOfFiniteType f] [IsSeparated f]
      [Algebra (Functions k K) X.functionField]
      [FiniteDimensional (Functions k K) X.functionField]
      (ht : relative f) (hd : 2 ≤ finrank (Functions k K) X.functionField) :
    GeometricThin K {z | ∃ y : Spec (.of K) ⟶ X,
      y ≫ f = Spec.map (CommRingCat.ofHom (MvPolynomial.eval z))}
  | union {s t} (hs : GeometricThin K s) (ht : GeometricThin K t) : GeometricThin K (s ∪ t)
  | subset {s t} (ht : GeometricThin K t) (h : s ⊆ t) : GeometricThin K s

/-- Every fixed thin set over K is visited at only finitely many indices. -/
def UH (K : Type) [Field K] (z : ℕ → Fin k → ℤ) : Prop :=
  ∀ T, GeometricThin K T → {m | coords K (z m) ∈ T}.Finite

/-- The universal Hilbert property over all number fields. -/
def AllUH (z : ℕ → Fin k → ℤ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], UH L z

end Covers

/-- A dummy entry 1 handles a zero-dimensional tuple as well. -/
def errorSize (a : Fin k → ℝ) (m : ℕ) (z : Fin k → ℤ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun j : Option (Fin k) => j.elim 1 (fun i => |(z i : ℝ) - a i ^ m|))

/-- Logarithm of the largest absolute error, with a lower cutoff of one before taking logs. -/
def logError (a : Fin k → ℝ) (m : ℕ) (z : Fin k → ℤ) : ℝ :=
  Real.log (errorSize a m z)

/-- The polynomial over the rational function field. -/
def generic (F : Family k K) : Polynomial (Functions k K) :=
  F.map (algebraMap _ _)

/-- Evaluation of all parameters at the given integer vector. -/
def specialize (F : Family k K) (z : Fin k → ℤ) : Polynomial K :=
  F.map (MvPolynomial.eval (fun i => (z i : K)))

/-- Total degree in the parameters and the additional variable together. -/
def totalDegree (F : Family k K) : ℕ :=
  F.support.sup fun n => n + (F.coeff n).totalDegree

/-- Nonzero coefficient positions indexed by the H exponent and Y multi-index. -/
def coeffIndex (F : Family k K) :=
  F.support.sigma fun n => (F.coeff n).support

/-- The coefficient vector used for the projective height. -/
def coeffTuple (F : Family k K) (i : ↥(coeffIndex F)) : K :=
  (F.coeff i.val.1).coeff i.val.2

/-- Logarithmic projective height of the coefficients divided by the field degree. -/
def polyHeight [NumberField K] (F : Family k K) : ℝ :=
  Height.logHeight (coeffTuple F) / Module.finrank ℚ K

/-- Logarithm of the absolute discriminant divided by the field degree. -/
def logDisc (K : Type) [Field K] [NumberField K] : ℝ :=
  Real.log |(NumberField.discr K : ℝ)| / Module.finrank ℚ K

/-- Distinct roots in an algebraic closure of the coefficient field. -/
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

/-- Specialization preserves degree, separability and the Galois permutation action. -/
def Preserved (F : Family k K) (z : Fin k → ℤ) : Prop :=
  (specialize F z).natDegree = F.natDegree ∧ (specialize F z).Separable ∧
    SameAction (generic F) (specialize F z)

/-- The field degree is at most B, the total degree at most D, and the generic
polynomial is separable of positive degree in the additional variable. -/
def Admissible [NumberField K] (B D : ℕ) (F : Family k K) : Prop :=
  Module.finrank ℚ K ≤ B ∧ 1 ≤ F.natDegree ∧ F.natDegree ≤ totalDegree F ∧
    totalDegree F ≤ D ∧ (generic F).Separable

/-- The common budget charges logarithmic rounding error, height and discriminant. -/
def cost [NumberField K] (a : Fin k → ℝ) (m : ℕ) (z : Fin k → ℤ) (F : Family k K) : ℝ :=
  logError a m z + polyHeight F + logDisc K

/-- For every pair of degree bounds, one positive budget rate and starting time
work for all allowable rounding vectors, number fields and polynomial families. -/
def Uniform (a : Fin k → ℝ) : Prop :=
  ∀ B D : ℕ, 1 ≤ B → 1 ≤ D → ∃ η : ℝ, 0 < η ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧
    ∀ m : ℕ, m₀ ≤ m → ∀ (z : Fin k → ℤ) (K : Type) [Field K] [NumberField K]
      (F : Family k K), Admissible B D F → cost a m z F ≤ η * m → Preserved F z

namespace Groups
open Equiv
variable {d : ℕ}

/-- Every permutation of the roots is induced by a base-field automorphism. -/
def Full (P : Polynomial K) : Prop :=
  ∀ π : Perm (RootSpace P), ∃ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
    ∀ x : RootSpace P, (π x).val = σ x.val

/-- Coefficients are indexed from 0, in descending order after the leading 1. -/
def monicFamily {R : Type} [CommRing R] (v : Fin d → R) : Polynomial R :=
  X^d + ∑ i, C (v i) * X^(d-(i.val+1))

/-- A monic rational polynomial with the prescribed integer coefficients. -/
def rationalFamily (v : Fin d → ℤ) : Polynomial ℚ := monicFamily fun i => (v i : ℚ)

/-- The polynomial has degree d, is separable and has full symmetric Galois group. -/
def SymmetricGroup (v : Fin d → ℤ) : Prop :=
  (rationalFamily v).natDegree = d ∧ (rationalFamily v).Separable ∧ Full (rationalFamily v)

/-- The lower coefficients of the monic polynomial with roots 1 through 5. -/
def splitFive : Fin 5 → ℤ := ![-15,85,-225,274,-120]

end Groups
end RPH

namespace PalomarRPH
open RPH RPH.Covers RPH.Groups Polynomial Filter

/-- Theorem I, conditions (i)–(iv). The exponents are positive and distinct. -/
theorem threshold {X : ℝ} {k : ℕ} (hX : 1 < X) (ha : IsAlgebraic ℚ X) (hk : 0 < k)
    (D : Fin k → ℕ) (hD : ∀ i, 0 < D i) (hi : Function.Injective D)
    (u : ℕ → Fin k → ℤ) (hu : BoundedRounding (powerTuple X D) u) :
    (Main.below X k ↔ UH ℚ u) ∧ (UH ℚ u ↔ AllUH u) ∧
    (AllUH u ↔ Uniform (powerTuple X D)) := by
  sorry

/-- Theorem I, final sentence. For the first exceptional power β and some q > 0,
the q-th powers of all conjugates of β generate a free abelian group of
rank r(X). Taking this power removes torsion and leaves the rank unchanged. -/
theorem multiplicative_rank {X : ℝ} (hX : 1 < X) (ha : IsAlgebraic ℚ X) {h : ℕ}
    (hm : IsLeast {n : ℕ | 0 < n ∧ (Main.Pisot (X^n) ∨ Main.Salem (X^n))} h) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K)
      (s : K →ₐ[ℚ] ℂ) (β : K), s β = ((X^h : ℝ) : ℂ) ∧ ∃ q : ℕ, 0 < q ∧
      ∃ g : Multiplicative (Fin (Main.threshold_rank (X^h)) → ℤ) →* Kˣ,
        Function.Injective g ∧ g.range = Subgroup.closure
          {u : Kˣ | ∃ σ : K ≃ₐ[ℚ] K, (u : K) = (σ β) ^ q} := by
  sorry

/-- Section 9.1. Round each coefficient of the geometric-series quintic separately. -/
theorem geometric_quintic :
    ∀ᶠ m : ℕ in atTop,
      SymmetricGroup (fun i : Fin 5 => ⌊((3:ℝ)/2)^((i.val+1)*m)⌋) := by
  sorry

/-- Section 9.1. Round the coefficients of the quintic with roots j(3/2)^m for j = 1,…,5. -/
theorem split_quintic :
    ∀ᶠ m : ℕ in atTop,
      SymmetricGroup (fun i : Fin 5 => ⌊(splitFive i:ℝ)*((3:ℝ)/2)^((i.val+1)*m)⌋) := by
  sorry

/-- Section 9.6. The two coefficients record the first m fractional decimal digits. -/
theorem decimal_quintic :
    ∀ᶠ m : ℕ in atTop,
      let P : ℚ[X] := Polynomial.X^5 + C (⌊(√2-1)*(10:ℝ)^m⌋ : ℚ) * Polynomial.X +
        C (⌊(√3-1)*(10:ℝ)^m⌋ : ℚ)
      P.natDegree = 5 ∧ P.Separable ∧ Groups.Full P := by
  sorry

end PalomarRPH
