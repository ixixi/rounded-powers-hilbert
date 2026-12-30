module

public import RPH.LogSmooth

@[expose] public section


/-! Rank and scalar maps of the stalk differential basis, determined
by the generic point and the given finite extension of Laurent fields. -/
noncomputable section
open Module NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.Projection RPH.ModelHeight RPH.Laurent RPH.Series
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {K E Ω α : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    [Algebra K E] [Algebra E Ω] [Algebra K Ω]
    [IsScalarTower E (RingOf E f.s l) Ω] [IsScalarTower K E Ω]
    (σ : V.X.functionField ≃+* Ω)
    (hσ : Compatible V σ) (hρ : ρ = algebraMap K E)
include hσ hρ

theorem stalk_tower (y : V.X) :
    let _ := (stalkConstants V y).toAlgebra
    let _ := (fromStalk σ y).toAlgebra
    IsScalarTower K (O y) Ω := by
  let _ := (stalkConstants V y).toAlgebra
  let _ := (fromStalk σ y).toAlgebra
  have : Nonempty (⊤ : V.X.Opens) := ⟨⟨y,trivial⟩⟩
  apply IsScalarTower.of_algebraMap_eq
  intro c
  change algebraMap K Ω c = fromStalk σ y (stalkConstants V y c)
  rw [IsScalarTower.algebraMap_apply K E Ω,stalk_constants_eq V ⊤ trivial]
  refine Eq.trans ?_ (fromStalk_germ σ (U := ⊤) (y := y) trivial _).symm
  exact ((hσ ⊤ trivial _).trans (constants_at_field (V := V) ⊤ hρ trivial c)).symm

variable [Algebra (TorusField E f.s l) Ω] [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω]

theorem fibre_basis (y : V.X) {u : α → E} (hu : IsTranscendenceBasis K u) :
    let _ := (stalkConstants V y).toAlgebra
    Nonempty (Basis (Slots α f.s l) (O y) (KaehlerDifferential K (O y))) := by
  let _ := (stalkConstants V y).toAlgebra
  let _ := (fromStalk σ y).toAlgebra
  have := stalk_tower σ hσ hρ y
  have := fraction_stalk σ y
  have := free_stalk V y
  let b := Module.Free.chooseBasis (O y) (KaehlerDifferential K (O y))
  obtain ⟨e,_⟩ := differential_basis (laurent_basis (L := Ω) (s := f.s) (l := l) hu)
  exact ⟨b.reindex ((genericFrame Ω b).indexEquiv e)⟩

end RPH.LogForm
