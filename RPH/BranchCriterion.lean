module

public import RPH.NoSmallPole
public import RPH.IntegralObservation
public import RPH.PrimePower
public import Mathlib.RingTheory.Etale.Locus

@[expose] public section


/-! Purity and the pole estimate are separate geometric inputs. The residue
sequence and the ring over which the height-one prime is taken are fixed. -/
noncomputable section
open NumberField Filter Module RPH.Moving RPH.Parameters RPH.GenericGerms
open RPH.GenericIndependence RPH.Laurent RPH.Projection RPH.GenericLaurent RPH.DivisorOrder
open scoped Classical Topology
namespace RPH.Box
variable {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {K E Ω : Type} [Field K] [NumberField K]
  [Field E] [Algebra K E] [Field Ω] {m : ℕ → ℕ} {S : Finset (FinitePlace K)}
  (f : LocalFrame a K) (P : Split (f.W c) p l)

include P in
/-- A prime Laurent factor forces a nontrivial torus, including when the
number of free affine coordinates has not yet been computed. -/
theorem rank_pos (hs : Weighted.Admissible f S) {F : RingOf E f.s l} (hF : Prime F) :
    0 < f.s := by
  obtain ⟨μ,_,he,hw⟩ := Weighted.deleted f P hs hF.ne_zero hF.not_isUnit 1
  by_contra! h
  have e (w : Moving.Place S) : Weighted.omega f l w (μ w) = 0 := by
    have hu : ofLex (ofLex (μ w)).1 = 0 := by
      funext i
      exact (i.isLt.not_ge (by omega)).elim
    exact (congrArg (Weighted.lambda f w) hu).trans (map_zero _)
  rw [Finset.sum_eq_zero fun w _ => e w,Nat.cast_one,one_mul] at he
  exact hw.ne he

/-- Purity for the normal finite cover of the specified Laurent ring. -/
def Pure (s l : ℕ) (E Ω : Type) [Field E] [Field Ω] [Algebra (RingOf E s l) Ω] : Prop :=
  let R := RingOf E s l
  let D := integralClosure R Ω
  (∀ (q : Ideal D) [q.IsPrime], q.height = 1 → Algebra.IsEtaleAt R q) → Algebra.Etale R D

local notation "R₀" => RingOf E f.s l
local notation "T₀" => FractionRing (RingOf E f.s l)
variable [Algebra (RingOf E f.s l) Ω]

/-- This is the geometric estimate for the pole at a branch divisor.
It is not a consequence of the field-theoretic construction of the pole. -/
def BranchEstimate (E : Type) [Field E] [Algebra (RingOf E f.s l) Ω]
    (m : ℕ → ℕ) (θ : Ω →+* Sequences K) : Prop :=
  ∀ (q : Ideal (integralClosure (RingOf E f.s l) Ω)) [q.IsPrime], q.height = 1 →
    ¬ Algebra.IsEtaleAt (RingOf E f.s l) q →
  ∀ v : AddValuation Ω (WithTop ℤ), HasCenter q v →
  ∀ ξ : Ω, v ξ = (↑(-1 : ℤ) : WithTop ℤ) →
    (∀ q' : Ideal (integralClosure (RingOf E f.s l) Ω),
      q'.IsPrime → q'.height = 1 → q' ≠ q → LocalFraction q' ξ) →
    ∃ S, Weighted.Admissible f S ∧ Low S m (θ ξ)

variable [Algebra (FractionRing (RingOf E f.s l)) Ω]
  [Algebra E Ω] [IsScalarTower E (FractionRing (RingOf E f.s l)) Ω]
  [IsScalarTower (RingOf E f.s l) (FractionRing (RingOf E f.s l)) Ω]
  [FiniteDimensional (FractionRing (RingOf E f.s l)) Ω] [CharZero E]

set_option maxHeartbeats 900000 in
theorem branch_criterion
    (st : FixedST K) (φ : E →+* Sequences K) (hφ : ∀ a, φ (algebraMap K E a) = emit K (fun _ => a))
    (hm : StrictMono m) (hsmall : SmallMap m φ)
    (z : ℕ → Fin k → ℤ)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))))
    (hu : ∀ F, F ≠ 0 → IsUnit (observe f φ P z m F))
    (θ : Ω →+* Sequences K) (hθ : ∀ x : R₀, θ (algebraMap R₀ Ω x) = observe f φ P z m x)
    (hpure : Pure f.s l E Ω)
    (hbranch : BranchEstimate (l := l) f E m θ) :
    Algebra.Etale R₀ (integralClosure R₀ Ω) := by
  obtain ⟨hg,hout⟩ := IntegralObservation.costs f P φ hm hsmall z he θ hθ
  apply hpure
  intro q hq hheight
  by_contra hb
  obtain ⟨F,hF,hc,v,hv,_,_,_,_,_,_,ξ,hξ,hother,_⟩ :=
    PrimePower.all_powers (E := E) (s := f.s) (l := l) Ω q hheight
  obtain ⟨S,hs,hfee⟩ := hbranch q hheight hb v hv ξ hξ hother
  have hinj : Function.Injective (algebraMap R₀ Ω) := by
    rw [IsScalarTower.algebraMap_eq R₀ T₀ Ω]
    exact (algebraMap T₀ Ω).injective.comp (IsFractionRing.injective R₀ T₀)
  obtain ⟨hR,hg',e,he',hve⟩ := PrimePower.index hinj hF hc hv
  have hpos := rank_pos f P hs hF
  exact no_small_pole f P hpos hs st φ hφ hm hsmall z he hu θ hθ hg
    (fun u _ hi => hout S hs u hi) hF v hR hg' he' hve hξ hfee

end RPH.Box
