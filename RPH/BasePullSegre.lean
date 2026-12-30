module

public import RPH.BasePullFamily
public import RPH.BaseModelMap

@[expose] public section


/-! A Segre system retaining the given parameters and the exact
product of local infinity parameters in its frames. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.ModelHeight.Fibre RPH.Projection RPH.Laurent RPH.LogForm
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Family.ft
variable {Y : Scheme.{0}} {R Ω E ι : Type} [CommRing R] [Field Ω] [Field E]
    {i : sp R ⟶ Y} {g : R →+* Ω} {κ : E →+* Ω} {F G : Family i g}

local notation "P₁" => ProjectiveLine.line
local notation "j₀" => ProjectiveLine.chart
variable (A : Pencil) (setup : Setup) (i : sp R ⟶ Y) (g : R →+* Ω) (κ : E →+* Ω)
    (x : ι → E) (u : ι → R) (f : ι → (Y ⟶ P₁)) (hu : ∀ j, g (u j) = κ (x j))
    (hf : ∀ j, i ≫ f j = atValue (u j) ≫ j₀)

include A setup hu hf in
theorem segre_coordinates (T : Finset ι) :
    ∃ F : Family i g, F.Over κ ∧ (∀ j ∈ T, F.Has (κ (x j))) ∧ ∀ (B : Subring Ω) (p : ι → Ω),
      (∀ j, Infinity B (κ (x j)) (p j)) → F.Clears B (∏ j ∈ T, p j) := by
  induction T using Finset.induction_on with
  | empty =>
    let F := A.initial setup i g
    have H : ∀ b, F.w b = 1 := A.initial_weights setup i g
    refine ⟨F,fun b => ⟨1,(map_one κ).trans (H b).symm⟩,by simp,fun B p _ => ?_⟩
    simp only [Family.Clears,Finset.prod_empty,H,mul_one]
    exact ⟨fun _ => B.one_mem,F.k,trivial⟩
  | @insert j T hj ih =>
    obtain ⟨F,hF,hx,h⟩ := ih
    let G := A.single setup i g (f j) (u j) (hf j)
    have hG : G.Over κ := by
      intro b
      change Bool at b
      cases b
      · exact ⟨1,map_one κ⟩
      · exact ⟨x j,(hu j).symm⟩
    refine ⟨G.product F setup,hG.product setup hF,?_,fun B p hp => ?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · have h : G.Has (κ (x k)) := ⟨true,hu k⟩
        simpa only [mul_one] using h.mul setup F.has_one
      simpa only [one_mul] using G.has_one.mul setup (hx _ hk)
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


attribute [local instance] Base.ring Base.alg Base.ft Base.dom Base.integral Base.op Base.proper
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral Cover.op Cover.proper
variable {K I : Type} [Field K] {ρ : K →+* E} {x : I → E} {B : Base ρ x}
variable [NumberField K] {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {η : Ω} {V : Cover f P ρ η}
    {σ : V.X.functionField ≃+* Ω} (τ : OverBase V B)
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))

include τ in
theorem OverBase.segre [Fintype I] (A : Pencil) (setup : Setup) :
    ∃ (M : Arithmetic V.π) (F : Family (V.i ≫ M.j) V.ι) (u : I → F.I),
      F.Over κ₀ ∧ (∀ j, F.w (u j) = κ₀ (x j)) ∧
      ∀ (C : Subring Ω) (p : I → Ω), (∀ j, Infinity C (κ₀ (x j)) (p j)) →
        F.Clears C (∏ j, p j) := by
  obtain ⟨M,q,hq⟩ := arithmetic V.π setup A (fun j => τ.proj ≫ B.q j)
  obtain ⟨F,hF,hx,h⟩ := segre_coordinates A setup (V.i ≫ M.j) V.ι κ₀ x (τ.map ∘ B.u) q
    (fun j => (τ.coordinate j).1) (fun j => by rw [Category.assoc,hq]; exact (τ.coordinate j).2)
    Finset.univ
  choose u hu using (fun j => hx j (Finset.mem_univ j))
  exact ⟨M,F,u,hF,hu,h⟩

end RPH.ModelHeight
