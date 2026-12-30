module

public import RPH.ModelHeightGenerated

@[expose] public section


/-! Segre coordinates for a finite product of projective lines,
including the empty product. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Family.ft
variable {Y Z : Scheme.{0}} {I R Ω : Type} [CommRing R] [Field Ω]
    {i : sp R ⟶ Y} {ι : R →+* Ω}

local notation "P₁" => ProjectiveLine.line
local notation "j₀" => ProjectiveLine.chart

inductive ProductLine (A : Pencil) (q : I → (Y ⟶ P₁)) : Finset I → Y.Modules → Prop where
  | empty : ProductLine A q ∅ (pb (specZIsTerminal.from Y ≫ atValue (1 : ℤ) ≫ j₀) A.H)
  | one (j : I) : ProductLine A q {j} (pb (q j) A.H)
  | more (j : I) {t : Finset I} (h : t.Nonempty) (hj : j ∉ t)
      {L : Y.Modules} (hl : ProductLine A q t L) :
      ProductLine A q (insert j t) (tensor (pb (q j) A.H) L)

def Family.inverse (setup : Setup) (g : Y ⟶ Z) (F : Family (i ≫ g) ι) : Family i ι where
  H := pb g F.H
  line := (setup.line _).pull g _ F.line
  I := F.I
  s := fun b => inverseSection (Iso.refl (pb g F.H)) (F.s b)
  gen := by
    intro y
    obtain ⟨b,hb⟩ := F.gen (g y)
    exact ⟨b,pull_generator (Iso.refl (pb g F.H)) (F.s b) y trivial hb⟩
  k := F.k
  frame := fun x => pull_generator (Iso.refl (pb g F.H)) (F.s F.k) (i x) trivial (F.frame x)
  w := F.w
  one := F.one
  ratio := by
    intro b
    apply Ratio.inverse (e := Iso.refl (pb g F.H))
    rw [Category.assoc]
    exact F.ratio b

theorem product_family (A : Pencil) (setup : Setup) (i : sp R ⟶ Y) (ι : R →+* Ω)
    (u : I → R) (q : I → (Y ⟶ P₁)) (he : ∀ j, i ≫ q j = atValue (u j) ≫ j₀)
    (t : Finset I) :
    ∃ F : Family i ι, ProductLine A q t F.H ∧ ∀ j ∈ t, ∃ b, F.w b = ι (u j) := by
  induction t using Finset.induction_on with
  | empty => exact ⟨A.initial setup i ι,.empty,by simp⟩
  | @insert j t hj ih =>
    let G := A.single setup i ι (q j) (u j) (he j)
    by_cases ht : t.Nonempty
    · obtain ⟨F,hF,hf⟩ := ih
      refine ⟨G.product F setup,.more j ht hj hF,?_⟩
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact ⟨(true,F.k),show ι _ * F.w F.k = _ by rw [F.one,mul_one]⟩
      obtain ⟨b,hb⟩ := hf a ha
      exact ⟨(G.k,b),show G.w G.k * F.w b = _ by rw [G.one,one_mul,hb]⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp ht,Finset.insert_empty]
    refine ⟨G,.one j,?_⟩
    intro a ha
    obtain rfl := Finset.mem_singleton.mp ha
    exact ⟨true,rfl⟩

end RPH.ModelHeight
