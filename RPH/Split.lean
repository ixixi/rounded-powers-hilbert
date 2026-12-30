module

public import RPH.SplitComparison
public import RPH.SplitRoot

@[expose] public section


/-! Corollary SPLIT and the root input to the moving-field argument. -/
noncomputable section
open scoped Classical
open RPH.Series RPH.Laurent Polynomial
namespace RPH.Splitting

variable {s l : ℕ} {E : Type} [Field E] [Countable E] [CharZero E]

/-- The conclusion for an arbitrary finite étale cover over E. -/
theorem closure_trivial (h : Comparison) (B : Type) [CommRing B]
    [Algebra (RingOf E s l) B] [Module.Finite (RingOf E s l) B] [Algebra.Etale (RingOf E s l) B] :
    ∃ n : ℕ, 0 < n ∧ ∃ ι : Type, Finite ι ∧
      Trivial B (power s l (algebraMap E (AlgebraicClosure E)) n) ι := by
  have : Countable (AlgebraicClosure E) := RegularConstants.closure_countable E
  exact geometric_trivial h _ B

/-- The same power works simultaneously for every equation with a root in
the function field of the given normalization. -/
theorem all_equations (h : Comparison) (Ω : Type) [Field Ω] [Algebra (RingOf E s l) Ω]
    [Algebra (TorusField E s l) Ω] [IsScalarTower (RingOf E s l) (TorusField E s l) Ω]
    [FiniteDimensional (TorusField E s l) Ω]
    [Module.Finite (RingOf E s l) (integralClosure (RingOf E s l) Ω)]
    [Algebra.Etale (RingOf E s l) (integralClosure (RingOf E s l) Ω)] :
    ∃ n : ℕ, 0 < n ∧ ∃ θ : TorusField E s l →+* Ambient (AlgebraicClosure E) s l,
      Powered (algebraMap E (AlgebraicClosure E)) n θ ∧
      ∀ Q : (TorusField E s l)[X], (∃ y : Ω, Q.eval₂ (algebraMap _ Ω) y = 0) →
        ∃ w, Q.eval₂ θ w = 0 := by
  obtain ⟨n,hn,ι,_,ht⟩ := closure_trivial (E := E) (s := s) (l := l) h
    (integralClosure (RingOf E s l) Ω)
  let j := algebraMap E (AlgebraicClosure E)
  obtain ⟨g,hg⟩ := fraction_embedding j hn Ω ht
  refine ⟨n,hn,substitution s l j hn,powered _ _ _ _,?_⟩
  rintro Q ⟨y,hy⟩
  exact ⟨g y,by rw [← hg,← Polynomial.hom_eval₂,hy,map_zero]⟩

theorem splits_at_power (h : Comparison) (D : Subfield E) (ha : Algebra.IsAlgebraic D E)
    {Q : (TorusField E s l)[X]} (hi : Irreducible Q) (hc : EtaleCover Q) :
    SplitsAtPower D Q := by
  let F := AlgebraicClosure D
  let j : E →ₐ[D] F := IsAlgClosed.lift
  have hj : j.toRingHom.comp D.subtype = algebraMap D F := RingHom.ext (fun x => j.commutes x)
  have : Countable F := RegularConstants.closure_countable D
  have : CharZero F := charZero_of_injective_ringHom j.injective
  let A := RingOf E s l
  let _ := ((AdjoinRoot.of Q).comp (algebraMap A _)).toAlgebra
  let B := integralClosure A (AdjoinRoot Q)
  have : Module.Finite A B := hc.1
  have : Algebra.Etale A B := hc.2
  obtain ⟨n,hn,ι,_,ht⟩ := geometric_trivial (s := s) (l := l) h j.toRingHom B
  exact ⟨j.toRingHom,hj,n,hn,substitution s l _ hn,powered s l _ hn,
    root_of_trivial j.toRingHom hn hi hc ht⟩

theorem etale_splits (h : Comparison) : EtaleSplits s := by
  intro l E _ _ _ D ha Q hi hc
  exact splits_at_power h D ha hi hc

end RPH.Splitting
