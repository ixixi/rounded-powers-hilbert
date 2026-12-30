module

public import RPH.ModelHeightFrame
public import RPH.ModelHeightRefine

@[expose] public section


/-! The remaining sections on the smooth projective model. The affine
open may be shrunk after choosing the sections and their trivializations. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Projection RPH.GenericLaurent RPH.Laurent RPH.Series RPH.DivisorOrder RPH.VojtaUse
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
attribute [local instance] RPH.ProjectiveLine.proper RPH.ProjectiveLine.chart_open

variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω}
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))

namespace Cover
variable (V : Cover f P ρ η)

inductive Sections : Prop where
  | mk (B A H : V.X.Modules) (hB : IsLine B) (hA : IsLine A) (hH : IsLine H) (hbig : Big V.π H)
    (d : Metric V.π (logCanonicalBundle V.π V.D)) (b : Metric V.π B) (e : Metric V.π A)
    (a₀ : Metric V.π H)
    (h₀ : IntegralGenerators V.i V.hi V.ι b κ₀) (h₁ : IntegralGenerators V.i V.hi V.ι e κ₀)
    (h₂ : IntegralGenerators V.i V.hi V.ι a₀ (RingHom.id Ω))
    (S : Finset (FinitePlace K)) (hS : Weighted.Admissible f S)
    (r s t : (V.R →ₐ[K] K) → K) (C : ℕ) (M N : Moving.Place S → ℝ) (hM : ∀ w, 0 < M w)
    (h : ChartSections V.i V.hi S d f P V.u V.tor b e r s t V.ξ C M N) :
    Sections

theorem to_chart (setup : Setup) (h : V.Sections) : HasChart f P ρ η := by
  obtain ⟨B,A,H,hB,hA,hH,hbig,d,b,e,a₀,h₀,h₁,h₂,S,hS,r,s,t,C,M,N,hM,h⟩ := h
  exact .mk V.R V.ring V.alg V.ft V.dom V.X RPH.ProjectiveLine.line V.π V.sm V.proper
    V.integral RPH.ProjectiveLine.proper V.i V.op V.hi V.ι V.inj V.hc V.u V.tor V.hu V.ht
    V.q (fun _ => RPH.ProjectiveLine.chart) (fun _ => RPH.ProjectiveLine.chart_open) V.hq
    V.D V.snc V.boundary B A H hB hA hH hbig d b e a₀ S hS
    (integral_generators V.i V.hi V.ι b κ₀ setup hB h₀ S)
    (integral_generators V.i V.hi V.ι e κ₀ setup hA h₁ S)
    (integral_generators V.i V.hi V.ι a₀ (RingHom.id Ω) setup hH h₂ S)
    r s t V.ξ C M N hM V.pole h

end Cover

/-- One can prescribe an additional finite family of functions, for
example generators of the field of parameters, before the resolution. -/
def BranchSections (f : LocalFrame a K) : Prop :=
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
    ∃ W : Finset Ω, ∀ V : Cover f P ρ ξ, V.extendsOn W →
      ∃ (r : V.R) (hr : r ≠ 0), (V.localize r hr).Sections

theorem charts_of_sections (f : LocalFrame a K) (setup : Setup) (h : BranchSections f) :
    BranchCharts f := by
  intro c hc p l P E _ ρ hρ Ω _ _ _ _ _ q _ hq hb v hv ξ hξ ho
  obtain ⟨W,hW⟩ := h c hc p l P E ρ hρ Ω q hq hb v hv ξ hξ ho
  obtain ⟨V,hV⟩ := cover_extra f P setup ρ hρ ξ W
  obtain ⟨r,hr,hs⟩ := hW V hV
  exact (V.localize r hr).to_chart setup hs

theorem pole_bound_of_sections (f : LocalFrame a K) (setup : Setup) (theoremA : Truncated)
    (h : BranchSections f) : PoleBoundAt f :=
  pole_bound f setup theoremA (charts_of_sections f setup h)

end RPH.ModelHeight
