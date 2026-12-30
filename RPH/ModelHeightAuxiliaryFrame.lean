module

public import RPH.ModelHeightSquares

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
theorem square_frame (hσ : Compatible V σ) (setup : Setup)
    (hV : V.extendsOn (baseValues u Ω)) :
    ∃ (B : V.X.Modules) (_ : IsLine B) (b : Metric V.π B)
        (S : RationalFrame (V := V) (H := B)),
      V.IntegralNear b κ₀ ∧
      ∀ (y : V.X) (W : RationalFrame (V := V) (H := B)), y ∈ W.U →
        ∀ p : Fin n → Ω, (∀ i, Infinity (fromStalk σ y).range (algebraMap E Ω (u i)) (p i)) →
          ∃ a : O y, S.ratio W b = (∏ i, p i ^ 2) * fromStalk σ y a := by
  obtain ⟨A⟩ := RPH.ProjectiveLine.pencil
  have hk (w) (hw : w ∈ baseValues u Ω) : ∃ z : E, κ₀ z = w := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    exact ⟨u i,(DFunLike.congr_fun (IsScalarTower.algebraMap_eq E (RingOf E f.s l) Ω).symm _)⟩
  obtain ⟨M,F,hF,hW⟩ := V.family_model setup A κ₀ _ hV hk
  let w := algebraMap E Ω ∘ u
  have hw (i) : F.Has (w i) := hW _ (Finset.mem_image_of_mem w (Finset.mem_univ i))
  obtain ⟨G,hG,hg⟩ := Family.monomials setup (show F.Over κ₀ from hF) w hw 2 Finset.univ
  have hl := (setup.line _).pull M.j _ G.line
  obtain ⟨b,hb,_⟩ := V.selected M G setup hG G.k (G.one.symm ▸ one_ne_zero)
  obtain ⟨S,hs⟩ := family_ratios M G b hσ setup
  refine ⟨_,hl,b,S,hb,?_⟩
  intro y W hy p hp
  obtain ⟨d,hd,he⟩ := clear_square p w (fun i => (hp i).imp And.left And.left)
  obtain ⟨i,hi⟩ := hg d hd
  obtain ⟨a,ha⟩ := global_ratio b hσ setup (V.fromFamily M G i) y W hy
  refine ⟨a,?_⟩
  rw [RationalFrame.ratio,← ha,hs,hi,← mul_div_assoc,← mul_assoc,he,one_mul]

end RPH.ModelHeight.Cover
