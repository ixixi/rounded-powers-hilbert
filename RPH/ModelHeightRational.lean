module

public import RPH.ModelHeightPoleCost
public import RPH.ModelHeightAt

@[expose] public section


/-! A rational frame is represented by a section on a dense open.
An identity of its generic ratios specializes wherever the frames
are defined. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.ModelHeight.Fibre RPH.Projection RPH.Laurent RPH.LogForm
open scoped Classical
namespace RPH.ModelHeight.Cover
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    {H : V.X.Modules} (d : Metric V.π H)
local notation "valOf" => OAI.NumberTheory.Vojta.value

structure RationalFrame {V : Cover f P ρ η} {H : V.X.Modules} where
  U : V.X.Opens
  mem : supp V.fieldPoint ∈ U
  t : Γ(H,U)
  gen : ∀ z hz, Generates H t z hz

variable {d}
namespace RationalFrame
variable (A B : RationalFrame (V := V) (H := H))

def value (d : Metric V.π H) (x : Pt V.π K) (hx : supp x.val ∈ A.U) : K :=
  valOf d.b A.t x.val hx

def generic (d : Metric V.π H) := valOf d.b A.t V.fieldPoint A.mem

def ratio (d : Metric V.π H) := A.generic d / B.generic d

theorem nonzero (d : Metric V.π H) (setup : Setup) (x : Pt V.π K) (hx : supp x.val ∈ A.U) :
    A.value d x hx ≠ 0 :=
  ((setup.fibre d.b x.val).unit A.t hx (A.gen _ hx)).ne_zero

theorem ratio_germ (d : Metric V.π H) (setup : Setup)
    {σ : V.X.functionField ≃+* Ω} (hσ : Compatible V σ)
    (x : Pt V.π K) (hx : supp x.val ∈ A.U) (hy : supp x.val ∈ B.U) :
    ∃ g : O (supp x.val), fromStalk σ _ g = A.ratio B d ∧
      A.value d x hx = evalAt x.val g * B.value d x hy := by
  obtain ⟨W,hW,i,j,r,he⟩ := section_multiple B.t A.t _ hy hx (B.gen _ hy)
  have : Nonempty W := ⟨⟨_,hW⟩⟩
  have h (z : V.X) (hz : z ∈ W) :
      germ H A.t z (j.le hz) = V.X.presheaf.germ W z hz r • germ H B.t z (i.le hz) := by
    have h₁ := congrArg (H.presheaf.germ W z hz) he
    erw [H.presheaf.germ_res_apply] at h₁
    exact h₁.trans (((presheaf H).germ_smul z W hz r _).trans
      (congrArg (V.X.presheaf.germ W z hz r • ·) (H.presheaf.germ_res_apply i z hz B.t)))
  refine ⟨V.X.presheaf.germ W _ hW r,?_,?_⟩
  · have hn : B.generic d ≠ 0 := ((setup.fibre d.b V.fieldPoint).unit B.t B.mem (B.gen _ _)).ne_zero
    rw [fromStalk_germ,ratio,eq_div_iff hn]
    have hg : inField σ W r = scalar (evalAt V.fieldPoint) W (field_mem W) r :=
      hσ W _ _
    rw [hg]
    symm
    change evalAt V.fieldPoint (d.b _ (germ H A.t _ A.mem)) = _
    rw [h _ (field_mem W),map_smul,smul_eq_mul,map_mul]
    rfl
  change evalAt x.val (d.b _ (germ H A.t _ hx)) = _
  rw [h _ hW,map_smul,smul_eq_mul,map_mul]
  rfl

end RationalFrame
end RPH.ModelHeight.Cover
