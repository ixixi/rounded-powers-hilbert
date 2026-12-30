module

public import RPH.LiftCriterion
public import RPH.SimplePrimeRadLimit
public import RPH.SimplePrimeLocal

@[expose] public section


/-! A bound on a fixed generic parameter sequence, before accounting for
the slopes at a finite set of places. -/
noncomputable section
open NumberField Filter RPH.Projection RPH.Moving RPH.Parameters RPH.GenericGerms
open RPH.GenericLaurent RPH.GenericTranslation RPH.GenericObservations RPH.Series
open RPH.GenericIndependence RPH.Laurent RPH.Box
open scoped Classical
namespace RPH.SimplePrime
variable {k : ℕ} {a : ℕ → Fin k → ℝ} {K : Type} [Field K] [NumberField K] (f : LocalFrame a K)

def PrimeBound : Prop :=
  ∀ (c : ℕ), c < f.M → ∀ (p l : ℕ) (P : Split (f.W c) p l)
    (z : ℕ → Fin k → ℤ) (m : ℕ → ℕ), StrictMono m →
    Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))) →
  ∀ (E : Type) [Field E] [Countable E] (ρ : K →+* E) (φ : E →+* Sequences K),
    FiniteParameters ρ → (∀ x, φ (ρ x) = emit K (fun _ => x)) → SmallMap m φ →
    ∀ G : RingOf E f.s l, G ≠ 0 → Squarefree G → ∀ b : ℕ → ℤ,
    emit K (fun n => (b n : K)) = observe f φ P z m G →
    ∀ (T : Finset (FinitePlace K)), ∃ S : Finset (FinitePlace K),
    T ⊆ S ∧ Weighted.Admissible f S ∧ (∀ᶠ n in atTop, b n ≠ 0) ∧
    ∃ u, Sublinear m u ∧ ∀ᶠ n in atTop,
      ModelHeight.away S (fun v => -Real.log (v (b n : K))) / (Module.finrank ℚ K : ℝ) ≤
        lograd (b n) + u n

end RPH.SimplePrime
