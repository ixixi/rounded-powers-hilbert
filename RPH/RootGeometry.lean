module

public import RPH.RootLink
public import RPH.RootParameters
public import RPH.RootPullback
public import Mathlib.RingTheory.Etale.Basic

@[expose] public section


/-! Two inputs remain at the geometric step. Splitting concerns a lifted
cover of a torus times affine space. Relative closedness concerns the
power map on that space after extending constants. -/
noncomputable section
open Filter Polynomial RPH.Parameters RPH.GenericGerms RPH.GenericLaurent
open RPH.Laurent RPH.Projection RPH.GenericIndependence
open scoped Classical
namespace RPH.Series
variable {k s p l c : ℕ} {a : ℕ → Fin k → ℝ}
  {K E C : Type} [Field K] [NumberField K] [Field E] [Field C]

abbrev TorusField (E : Type) [Field E] (s l : ℕ) := FractionRing (RingOf E s l)

def torusIn (u : RingOf E s l) : TorusField E s l :=
  algebraMap (RingOf E s l) _ u

abbrev Ambient (C : Type) [Field C] (s l : ℕ) := Functions s (Functions l C)

def Powered (j : E →+* C) (N : ℕ)
    (θ : TorusField E s l →+* Ambient C s l) : Prop :=
  (∀ e : E, θ (torusIn (algebraMap E _ e)) =
    algebraMap (Functions l C) _ (algebraMap C _ (j e))) ∧
  (∀ u, θ (torusIn (torusMon E l u)) =
    ∏ i, (Constants.pol (MvPolynomial.X i) ^ N) ^ u i) ∧
  ∀ i, θ (torusIn (affineMon E s i)) =
    algebraMap (Functions l C) _ (Constants.pol (MvPolynomial.X i))

def phiBase (f : LocalFrame a K) (P : Split (f.W c) p l) (ρ : K →+* E)
    (b : Fin p → E) (D : Subfield E) : Params k D →+* RingOf E f.s l :=
  (GenericBack.substitution f P ρ b).comp (MvPolynomial.map D.subtype)

def RegularAfterPower (f : LocalFrame a K) : Prop :=
  ∀ (c : ℕ), c < f.M → f.GoodAt c →
  ∀ (p l : ℕ) (P : Split (f.W c) p l) (E : Type) [Field E] [Countable E]
    (ρ : K →+* E) (b : Fin p → E) (D : Subfield E), Algebra.IsAlgebraic D E →
  ∀ (hi : Function.Injective (phiBase f P ρ b D))
    (j : E →+* AlgebraicClosure D), j.comp D.subtype = algebraMap D _ →
  ∀ (N : ℕ), 0 < N → ∀ θ : TorusField E f.s l →+* Ambient (AlgebraicClosure D) f.s l,
    Powered j N θ →
    ∃ ψ : Functions k (AlgebraicClosure D) →+* Ambient (AlgebraicClosure D) f.s l,
      ClosedImage ψ ∧
      ψ.comp (Constants.changeField k (algebraMap D _)) = θ.comp (baseMap _ hi)

def SplitsAtPower (D : Subfield E) (P : (TorusField E s l)[X]) : Prop :=
  ∃ j : E →+* AlgebraicClosure D, j.comp D.subtype = algebraMap D _ ∧
  ∃ N : ℕ, 0 < N ∧ ∃ θ : TorusField E s l →+* Ambient (AlgebraicClosure D) s l,
    Powered j N θ ∧ ∃ w, P.eval₂ θ w = 0

def EtaleCover (Q : (TorusField E s l)[X]) : Prop :=
  let _ := ((AdjoinRoot.of Q).comp (algebraMap (RingOf E s l) _)).toAlgebra
  let R := integralClosure (RingOf E s l) (AdjoinRoot Q)
  Module.Finite (RingOf E s l) R ∧ Algebra.Etale (RingOf E s l) R

def EtaleSplits (s : ℕ) : Prop :=
  ∀ (l : ℕ) (E : Type) [Field E] [Countable E] [CharZero E]
    (D : Subfield E), Algebra.IsAlgebraic D E →
  ∀ Q : (TorusField E s l)[X], Irreducible Q → EtaleCover Q → SplitsAtPower D Q

def LiftEtaleAt (f : LocalFrame a K) : Prop :=
  ∀ (c : ℕ), c < f.M → ∀ (p l : ℕ) (P : Split (f.W c) p l)
    (z : ℕ → Fin k → ℤ) (m : ℕ → ℕ), StrictMono m →
    Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))) →
  ∀ (E : Type) [Field E] [Countable E] (ρ : K →+* E) (φ : E →+* Sequences K),
    FiniteParameters ρ → (∀ x, φ (ρ x) = emit K (fun _ => x)) → SmallMap m φ →
    Algebra.IsAlgebraic (descended (algebraMap ℚ K) φ) E →
  ∀ (hu : ∀ v, v ≠ 0 → IsUnit (observe f φ P z m v))
    (Q : (TorusField E f.s l)[X]), Irreducible Q →
  ∀ (r : ℕ → ℕ) (hr : StrictMono r) (τ : AdjoinRoot Q →+* Sequences K),
    τ.comp (AdjoinRoot.of Q) = (restrict K hr).comp (observed _ hu) →
    EtaleCover Q

end RPH.Series
