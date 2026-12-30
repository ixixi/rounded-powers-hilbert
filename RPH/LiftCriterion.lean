module

public import RPH.BranchCriterion
public import RPH.RootConclusions

@[expose] public section


/-! Passage to the root cover. The geometric statements concern the
height-one primes of a normalization in any finite extension. The
subsequence, the parameter field and the extension of the observation
map are supplied by specialization. -/
noncomputable section
open Filter Polynomial RPH.Projection RPH.Moving RPH.Parameters RPH.GenericGerms
open RPH.GenericLaurent RPH.GenericTranslation RPH.GenericObservations
open RPH.GenericIndependence RPH.Laurent RPH.Box
open scoped Classical
namespace RPH.Series
variable {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {K E : Type} [Field K] [NumberField K] [Field E]
  (f : LocalFrame a K)

theorem observe_restrict (φ : E →+* Sequences K) (P : Split (f.W c) p l)
    (z : ℕ → Fin k → ℤ) (m : ℕ → ℕ) {r : ℕ → ℕ} (hr : StrictMono r)
    (F : RingOf E f.s l) :
    observe f ((restrict K hr).comp φ) P z (m ∘ r) F =
      restrict K hr (observe f φ P z m F) := by
  rw [observe,observe,GenericLaurent.evaluate,GenericLaurent.evaluate]
  simp only [RingHom.comp_apply,map_sum,map_mul,mon,powProduct,
    map_prod,map_pow,tG,zG,restrict_emit]
  rfl

def Purity (s : ℕ) : Prop :=
  ∀ (l : ℕ) (E : Type) [Field E] [CharZero E] (Ω : Type) [Field Ω]
    [Algebra (RingOf E s l) Ω] [Algebra (TorusField E s l) Ω]
    [IsScalarTower (RingOf E s l) (TorusField E s l) Ω]
    [FiniteDimensional (TorusField E s l) Ω], Pure s l E Ω

def PoleBoundAt : Prop :=
  ∀ (c : ℕ), c < f.M → ∀ (p l : ℕ) (P : Split (f.W c) p l)
    (z : ℕ → Fin k → ℤ) (m : ℕ → ℕ), StrictMono m →
    Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))) →
  ∀ (E : Type) [Field E] (ρ : K →+* E) (φ : E →+* Sequences K),
    FiniteParameters ρ → (∀ x, φ (ρ x) = emit K (fun _ => x)) → SmallMap m φ →
  ∀ (Ω : Type) [Field Ω] [Algebra (RingOf E f.s l) Ω] [Algebra (TorusField E f.s l) Ω]
    [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω] (τ : Ω →+* Sequences K),
    (∀ x, τ (algebraMap (RingOf E f.s l) Ω x) = observe f φ P z m x) →
    BranchEstimate (l := l) f E m τ

set_option maxHeartbeats 900000 in
theorem liftAt (st : FixedST K) (purity : Purity f.s) (pole : PoleBoundAt f) : LiftEtaleAt f := by
  intro c hc p l P z m hm he E _ _ ρ φ hfg hφ hs _ hu Q hi r hr τ hτ
  let _ := ρ.toAlgebra
  have : CharZero E := charZero_of_injective_ringHom ρ.injective
  apply (LaurentNormal.cover_iff hi).mpr
  intro
  let R := RingOf E f.s l
  let T := TorusField E f.s l
  let Ω := AdjoinRoot Q
  let _ : Fact (Irreducible Q) := ⟨hi⟩
  have : FiniteDimensional T Ω := Module.Finite.of_basis (AdjoinRoot.powerBasis hi.ne_zero).basis
  have ht := IsScalarTower.of_algebraMap_eq' (R := R) (S := T) (A := Ω) rfl
  let _ : Algebra E Ω := ((AdjoinRoot.of Q).comp (algebraMap E T)).toAlgebra
  have ht' := IsScalarTower.of_algebraMap_eq' (R := E) (S := T) (A := Ω) rfl
  let ψ := (restrict K hr).comp φ
  have hψ (x) : ψ (ρ x) = emit K (fun _ => x) := by
    simp only [ψ,RingHom.comp_apply,hφ,restrict_emit]
    rfl
  have hsmall := Genericity.small_restrict φ hs hr
  have hθ (x : R) : τ (algebraMap R Ω x) = observe f ψ P z (m ∘ r) x := by
    rw [observe_restrict]
    have h := DFunLike.congr_fun hτ (algebraMap R T x)
    rw [RingHom.comp_apply,RingHom.comp_apply,observed,IsLocalization.lift_eq] at h
    exact h
  refine branch_criterion f P st ψ hψ (hm.comp hr) hsmall z (he.restrict hr) ?_ τ hθ ?_ ?_
  · intro x hx
    rw [observe_restrict]
    exact (hu x hx).map _
  · exact purity l E Ω
  · exact pole c hc p l P z _ (hm.comp hr) (he.restrict hr) E ρ ψ hfg hψ hsmall Ω τ hθ

theorem uniformAt (st : FixedST K) (hg : f.Good) (purity : Purity f.s)
    (pole : PoleBoundAt f) (splitting : EtaleSplits f.s) : UniformAt a :=
  f.uniform_of_covers st hg (liftAt f st purity pole) splitting

end RPH.Series

namespace RPH.Series
variable {k : ℕ} {a : Fin k → ℝ} {K : Type} [Field K] [NumberField K] (f : Frame a K)

abbrev PoleBound := PoleBoundAt f.localFrame

theorem lift (st : FixedST K) (purity : Purity f.s) (pole : PoleBound f) : LiftEtale f :=
  liftAt f.localFrame st purity pole

theorem uniform (st : FixedST K) (hg : f.Good) (purity : Purity f.s)
    (pole : PoleBound f) (splitting : EtaleSplits f.s) : Uniform a :=
  f.uniform_of_covers st hg (lift f st purity pole) splitting

end RPH.Series
