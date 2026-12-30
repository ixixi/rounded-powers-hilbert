module

public import RPH.ModelHeightInside
public import RPH.LogUniform

@[expose] public section


/-! Assemble all arithmetic inputs on one resolved cover. The chosen
logarithmic frame and the first base frame are independent of the pole
orders and the auxiliary polynomial. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.ModelHeight.Fibre RPH.Projection RPH.Laurent RPH.LogForm
open RPH.DivisorOrder RPH.Series
open scoped Classical
namespace RPH.ModelHeight.Cover
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper Family.ft
variable {K E Ω α : Type} [Field K] [NumberField K] [Field E] [Field Ω] [Fintype α]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))

def Paired [Algebra K E] [Algebra E Ω] [Algebra K Ω] (L : ∀ y, LocalData V y) : Prop :=
  ∃ (B : V.X.Modules) (_ : IsLine B)
    (d : Metric V.π (logCanonicalBundle V.π V.D)) (b : Metric V.π B)
    (R : RationalFrame (V := V) (H := logCanonicalBundle V.π V.D))
    (S : RationalFrame (V := V) (H := B)),
    V.IntegralNear b κ₀ ∧ RegularPair d b R S L ∧ Inside d b R S

variable [Algebra (TorusField E f.s l) Ω] [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω]

set_option maxHeartbeats 1300000 in
theorem reach (setup : Setup) (h : BranchPurity) (hreg : RegularFactorial)
    (q : Ideal (integralClosure (RingOf E f.s l) Ω)) [q.IsPrime]
    (hq : q.height = 1) (hn : ¬ Algebra.IsEtaleAt (RingOf E f.s l) q)
    (hr : ∀ r : Ideal (integralClosure (RingOf E f.s l) Ω), r.IsPrime →
      r.height = 1 → r ≠ q → LocalFraction r η) :
    let _ := ρ.toAlgebra
    let _ := (κ₀).toAlgebra
    let _ := ((κ₀).comp ρ).toAlgebra
    ∀ (x : α → E), IntermediateField.adjoin K (Set.range x) = ⊤ →
      V.extendsOn (baseValues x Ω) →
      ∀ (σ : V.X.functionField ≃+* Ω), Compatible V σ →
      ∀ L : ∀ y, LocalData V y, (∀ y, (L y).embed = fromStalk σ y) → Coherent L →
      Paired L → ∃ (r : V.R) (hr : r ≠ 0), (V.localize r hr).LogSections := by
  intro _ _ _ x hx hV σ hσ L he hcoh hpair
  have : IsScalarTower K E Ω := .of_algebraMap_eq' rfl
  have : IsScalarTower E (RingOf E f.s l) Ω := .of_algebraMap_eq' rfl
  obtain ⟨A⟩ := RPH.ProjectiveLine.pencil
  have hk (w) (hw : w ∈ baseValues x Ω) : ∃ z : E, κ₀ z = w := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    exact ⟨x i,rfl⟩
  obtain ⟨M,F,hF,hW⟩ := V.family_model setup A κ₀ _ hV hk
  choose u hu using fun i => hW _ (Finset.mem_image_of_mem (algebraMap E Ω ∘ x)
    (Finset.mem_univ i))
  obtain ⟨J⟩ := pole_equations M F L σ u (x := x) hu hσ he hcoh
    (normal_open V hreg) hx rfl setup h q hq hn hr
  obtain ⟨D,hd⟩ := V.integral_correction M F setup hF x (fun i => ⟨u i,hu i⟩) J.form
  obtain ⟨T,hT⟩ := corrected_charts hu hσ rfl setup J D
  obtain ⟨B,hB,d,b,R,S,hb,hregular,hinside⟩ := hpair
  obtain ⟨U,hU,ho⟩ := outside d b R S setup hσ he hregular hd T hT
  exact log_sections b S d setup hB hb hinside U hU ho

end RPH.ModelHeight.Cover
