module

public import RPH.ModelHeightSquares

@[expose] public section


/-! The full Segre system contains both affine coordinates of each
projective line. At every stalk, multiplication by the product of the
infinity parameters makes all the weights regular, with one equal to one. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.ModelHeight.Fibre RPH.Projection RPH.Laurent RPH.LogForm
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Family.ft
variable {Y : Scheme.{0}} {R Ω E ι : Type} [CommRing R] [Field Ω] [Field E]
    {i : sp R ⟶ Y} {g : R →+* Ω} {κ : E →+* Ω} {F G : Family i g}

def Family.Clears (F : Family i g) (B : Subring Ω) (q : Ω) : Prop :=
  (∀ j, q * F.w j ∈ B) ∧ ∃ j, q * F.w j = 1

theorem Family.Clears.product (setup : Setup) {B : Subring Ω} {q r : Ω}
    (h : F.Clears B q) (k : G.Clears B r) : (F.product G setup).Clears B (q*r) := by
  constructor
  · intro j
    change q*r*(F.w j.1 * G.w j.2) ∈ B
    rw [mul_mul_mul_comm]
    exact B.mul_mem (h.1 _) (k.1 _)
  obtain ⟨j,hj⟩ := h.2
  obtain ⟨k,hk⟩ := k.2
  refine ⟨(j,k),?_⟩
  change q*r*(F.w j * G.w k) = 1
  rw [mul_mul_mul_comm,hj,hk,one_mul]

local notation "P₁" => ProjectiveLine.line
local notation "j₀" => ProjectiveLine.chart
variable (A : Pencil) (setup : Setup) (i : sp R ⟶ Y) (g : R →+* Ω) (κ : E →+* Ω)
    (x : ι → E) (u : ι → R) (f : ι → (Y ⟶ P₁)) (hu : ∀ j, g (u j) = κ (x j))
    (hf : ∀ j, i ≫ f j = atValue (u j) ≫ j₀)

include A setup hu hf in
theorem segre_family (T : Finset ι) :
    ∃ F : Family i g, F.Over κ ∧ ∀ (B : Subring Ω) (p : ι → Ω),
      (∀ j, Infinity B (κ (x j)) (p j)) → F.Clears B (∏ j ∈ T, p j) := by
  induction T using Finset.induction_on with
  | empty =>
    let F := A.initial setup i g
    have H : ∀ b, F.w b = 1 := A.initial_weights setup i g
    refine ⟨F,fun b => ⟨1,(map_one κ).trans (H b).symm⟩,fun B p _ => ?_⟩
    simp only [Family.Clears,Finset.prod_empty,H,mul_one]
    exact ⟨fun _ => B.one_mem,F.k,trivial⟩
  | @insert j T hj ih =>
    obtain ⟨F,hF,h⟩ := ih
    let G := A.single setup i g (f j) (u j) (hf j)
    have hG : G.Over κ := by
      intro b
      change Bool at b
      cases b
      · exact ⟨1,map_one κ⟩
      · exact ⟨x j,(hu j).symm⟩
    refine ⟨G.product F setup,hG.product setup hF,fun B p hp => ?_⟩
    rw [Finset.prod_insert hj]
    apply Family.Clears.product setup _ (h B p hp)
    have hz : p j ∈ B ∧ p j * g (u j) ∈ B ∧ (p j = 1 ∨ p j * g (u j) = 1) := by
      rw [hu]
      rcases hp j with ⟨e,he⟩|⟨e,he⟩
      · rw [e,one_mul]
        exact ⟨B.one_mem,he,Or.inl rfl⟩
      · rw [e]
        exact ⟨he,B.one_mem,Or.inr rfl⟩
    constructor
    · intro b
      change Bool at b
      cases b
      · exact (mul_one (p j)).symm ▸ hz.1
      · exact hz.2.1
    rcases hz.2.2 with h|h
    · exact ⟨false,(mul_one _).trans h⟩
    · exact ⟨true,h⟩

end RPH.ModelHeight
