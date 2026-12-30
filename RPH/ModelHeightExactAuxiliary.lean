module

public import RPH.ModelHeightSegreUnits

@[expose] public section


/-! One generated integral line supplies the square correction in all
stalks, simultaneously for all choices of the infinity parameters. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.ModelHeight.Fibre RPH.Projection RPH.Laurent RPH.LogForm
open scoped Classical
namespace RPH.ModelHeight.Cover
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper Family.ft
variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c n : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    {σ : V.X.functionField ≃+* Ω}
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))
local notation "valOf" => OAI.NumberTheory.Vojta.value

variable [Algebra E Ω] [IsScalarTower E (RingOf E f.s l) Ω] (u : Fin n → E)

set_option maxHeartbeats 900000 in
theorem exact_square_frame (hσ : Compatible V σ) (setup : Setup)
    (hV : V.extendsOn (baseValues u Ω)) :
    ∃ (B : V.X.Modules) (_ : IsLine B) (b : Metric V.π B)
        (S : RationalFrame (V := V) (H := B)),
      V.IntegralNear b κ₀ ∧
      ∀ (y : V.X) (W : RationalFrame (V := V) (H := B)), y ∈ W.U →
        ∀ p : Fin n → Ω, (∀ i, Infinity (fromStalk σ y).range (algebraMap E Ω (u i)) (p i)) →
          ∃ a : (O y)ˣ, S.ratio W b = (∏ i, p i ^ 2) * fromStalk σ y a := by
  obtain ⟨A⟩ := RPH.ProjectiveLine.pencil
  let w := algebraMap E Ω ∘ u
  choose v q hv hq using fun j => hV _ (Finset.mem_image_of_mem w (Finset.mem_univ j))
  obtain ⟨M,t,ht⟩ := arithmetic V.π setup A q
  have he : κ₀ = algebraMap E Ω := (IsScalarTower.algebraMap_eq E (RingOf E f.s l) Ω).symm
  have h (j) : V.ι (v j) = κ₀ (u j) := (hv j).trans (DFunLike.congr_fun he.symm _)
  obtain ⟨F,hF,hf⟩ := segre_family A setup (V.i ≫ M.j) V.ι κ₀ u v t h
    (fun j => by rw [Category.assoc,ht,hq]) Finset.univ
  let G := F.product F setup
  have hG : G.Over κ₀ := hF.product setup hF
  have hl := (setup.line _).pull M.j _ G.line
  obtain ⟨b,hb,_⟩ := V.selected M G setup hG G.k (G.one.symm ▸ one_ne_zero)
  obtain ⟨S,hs⟩ := family_ratios M G b hσ setup
  refine ⟨_,hl,b,S,hb,?_⟩
  intro y W hy p hp
  have H := hf (fromStalk σ y).range p (fun j => by rw [he]; exact hp j)
  have H' : G.Clears (fromStalk σ y).range (∏ i, p i ^ 2) := by
    rw [Finset.prod_pow,pow_two]
    exact H.product setup H
  exact segre_unit M G b hσ setup S hs y W hy _ H'

end RPH.ModelHeight.Cover
