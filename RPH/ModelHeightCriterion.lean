module

public import RPH.ModelHeightSpecialize
public import RPH.LiftCriterion

@[expose] public section


/-! The remaining geometric input for the denominator bound. It makes no
reference to germs, approximation times, generic sequences, counting
functions or global heights. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Box RPH.Moving RPH.Projection RPH.GenericGerms RPH.Parameters RPH.DivisorOrder
open RPH.GenericIndependence RPH.GenericLaurent RPH.Laurent RPH.VojtaUse RPH.Series
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} (f : LocalFrame a K) (P : Split (f.W c) p l)
    [Algebra (RingOf E f.s l) Ω]
local notation "R₀" => RingOf E f.s l
local notation "κ₀" => RingHom.comp (algebraMap R₀ Ω) (algebraMap E R₀)

inductive HasChart (ρ : K →+* E) (η : Ω) : Prop where
  | mk (R : Type) (_ : CommRing R) (_ : Algebra K R) (_ : Algebra.FiniteType K R)
    (_ : IsDomain R) (X T : Scheme.{0}) (π : X ⟶ sp K)
    (_ : Smooth π) (_ : IsProper π) (_ : AlgebraicGeometry.IsIntegral X)
    (_ : IsProper (terminal.from T))
    (i : sp R ⟶ X) (_ : IsOpenImmersion i) (hi : i ≫ π = spMap (algebraMap K R))
    (ι : R →+* Ω) (_ : Function.Injective ι)
    (_ : ∀ a, ι (algebraMap K R a) = κ₀ (ρ a))
    (u : Index f.s l → R) (tor : (Fin f.s → ℤ) → R)
    (_ : ∀ j, ι (u j) = algebraMap R₀ Ω (monomial E f.s l j))
    (_ : ∀ b ∈ f.support, ι (tor b) = algebraMap R₀ Ω (torusMon E l b))
    (q : Index f.s l → (X ⟶ T)) (j : Index f.s l → (sp (Polynomial ℤ) ⟶ T))
    (_ : ∀ b, IsOpenImmersion (j b)) (_ : ∀ b, i ≫ q b = atValue (u b) ≫ j b)
    (D : X.IdealSheafData) (_ : HasSimpleNormalCrossings D)
    (_ : (D.support : Set X) = (commonOpen q j)ᶜ)
    (B A H : X.Modules) (_ : IsLine B) (_ : IsLine A) (_ : IsLine H) (_ : Big π H)
    (d : Metric π (logCanonicalBundle π D)) (b : Metric π B) (e : Metric π A) (a₀ : Metric π H)
    (S : Finset (FinitePlace K)) (_ : Weighted.Admissible f S)
    (_ : ChartGenerators i hi S ι b κ₀) (_ : ChartGenerators i hi S ι e κ₀)
    (_ : ChartGenerators i hi S ι a₀ (RingHom.id Ω))
    (r s t : (R →ₐ[K] K) → K) (ξ : R) (C : ℕ) (M N : Moving.Place S → ℝ)
    (hM : ∀ w, 0 < M w) (hη : ι ξ = η) (h : ChartSections i hi S d f P u tor b e r s t ξ C M N) :
    HasChart ρ η

def BranchCharts : Prop :=
  ∀ (c : ℕ), c < f.M → ∀ (p l : ℕ) (P : Split (f.W c) p l)
    (E : Type) [Field E] (ρ : K →+* E), FiniteParameters ρ →
  ∀ (Ω : Type) [Field Ω] [Algebra (RingOf E f.s l) Ω] [Algebra (TorusField E f.s l) Ω]
    [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω]
    (q : Ideal (integralClosure (RingOf E f.s l) Ω)) [q.IsPrime], q.height = 1 →
    ¬ Algebra.IsEtaleAt (RingOf E f.s l) q →
  ∀ v : AddValuation Ω (WithTop ℤ), HasCenter q v →
  ∀ ξ : Ω, v ξ = (↑(-1 : ℤ) : WithTop ℤ) →
    (∀ q' : Ideal (integralClosure (RingOf E f.s l) Ω),
      q'.IsPrime → q'.height = 1 → q' ≠ q → LocalFraction q' ξ) →
    HasChart f P ρ ξ

set_option maxHeartbeats 1000000 in
theorem pole_bound (setup : Setup) (theoremA : Truncated)
    (models : BranchCharts f) : PoleBoundAt f := by
  intro c hc p l P z m hm he E _ ρ φ hfg hφ hs Ω _ _ _ _ _ τ hτ q hq hh hb v hv η hη hother
  obtain ⟨R,hR,hKR,hft,hR',X,T,π,hsm,hpr,hX,hT,i,hi',hi,ι,hι,hc',u,tor,hu,ht,
    Q,j,hj,hQ,D,hD,hd,B,A,H,hB,hA,hH,hbig,d,b,e,a₀,S,hS,h₀,h₁,h₂,r,s,t,ξ,C,M,N,hM,hξη,h⟩ :=
    models c hc p l P E ρ hfg Ω q hh hb v hv η hη hother
  refine ⟨S,hS,?_⟩
  rw [← hξη]
  exact specialize f P setup theoremA z m hm he ρ φ hφ hs τ hτ i hi ι hι hc'
    u tor hu ht Q j hQ D hD hd B A H hB hA hH hbig d b e a₀ S hS h₀ h₁ h₂ r s t ξ C M N hM h

end RPH.ModelHeight
