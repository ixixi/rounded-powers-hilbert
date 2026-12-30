module

public import RPH.ModelHeightGenerated
public import RPH.ModelHeightInputs

@[expose] public section


/-! Only the logarithmic and polar equations and their auxiliary lines
remain. The big line is constructed on the resolved model. -/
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

inductive LogSections : Prop where
  | mk (B A : V.X.Modules) (hB : IsLine B) (hA : IsLine A)
    (d : Metric V.π (logCanonicalBundle V.π V.D)) (b : Metric V.π B) (e : Metric V.π A)
    (h₀ : IntegralGenerators V.i V.hi V.ι b κ₀) (h₁ : IntegralGenerators V.i V.hi V.ι e κ₀)
    (S : Finset (FinitePlace K)) (hS : Weighted.Admissible f S)
    (r s t : (V.R →ₐ[K] K) → K) (C : ℕ) (M N : Moving.Place S → ℝ) (hM : ∀ w, 0 < M w)
    (h : ChartSections V.i V.hi S d f P V.u V.tor b e r s t V.ξ C M N) :
    LogSections

theorem sections_of_log (setup : Setup) (A : Pencil) (W : Finset Ω)
    (hW : V.extendsOn W)
    (hw : let _ := (RingHom.comp κ₀ ρ).toAlgebra
          Algebra.IsAlgebraic (IntermediateField.adjoin K (↑W : Set Ω)) Ω)
    (h : V.LogSections) : V.Sections := by
  obtain ⟨H,hH,hbig,a₀,h₂⟩ := V.big_model setup A W hW hw
  obtain ⟨B,E,hB,hE,d,b,e,h₀,h₁,S,hS,r,s,t,C,M,N,hM,h⟩ := h
  exact .mk B E H hB hE hH hbig d b e a₀ h₀ h₁ h₂ S hS r s t C M N hM h

end Cover

def BranchLogSections (f : LocalFrame a K) : Prop :=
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
      ∃ (r : V.R) (hr : r ≠ 0), (V.localize r hr).LogSections

theorem branch_sections_of_log (f : LocalFrame a K) (setup : Setup) (A : Pencil)
    (h : BranchLogSections f) : BranchSections f := by
  intro c hc p l P E _ ρ hρ Ω _ _ _ _ _ q _ hq hb v hv ξ hξ ho
  obtain ⟨W,hW⟩ := h c hc p l P E ρ hρ Ω q hq hb v hv ξ hξ ho
  obtain ⟨T,hT⟩ := field_generators (f := f) (l := l) (Ω := Ω) hρ
  refine ⟨W ∪ T,?_⟩
  intro V hV
  obtain ⟨r,hr,hs⟩ := hW V (fun w hw => hV w (Finset.mem_union_left T hw))
  have ht := V.extendsOn_localize T (fun w hw => hV w (Finset.mem_union_right W hw)) r hr
  refine ⟨r,hr,(V.localize r hr).sections_of_log setup A T ht ?_ hs⟩
  intro _
  rw [hT]
  exact ⟨fun x => isAlgebraic_algebraMap (⟨x,by simp⟩ : (⊤ : IntermediateField K Ω))⟩

theorem pole_bound_of_log (f : LocalFrame a K) (setup : Setup) (theoremA : Truncated) (A : Pencil)
    (h : BranchLogSections f) : PoleBoundAt f :=
  pole_bound_of_sections f setup theoremA (branch_sections_of_log f setup A h)

end RPH.ModelHeight
