module

public import RPH.ModelHeightRatio

@[expose] public section


/-! A generated line with a frame on the affine chart and its coordinates
at the prescribed field-valued point. The chart need not be open on
the arithmetic model. -/
noncomputable section
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {X Y : Scheme.{0}} {R Ω : Type} [CommRing R] [Field Ω]
    {i : sp R ⟶ Y} {ι : R →+* Ω}

structure Family (i : sp R ⟶ Y) (ι : R →+* Ω) where
  H : Y.Modules
  line : IsLine H
  I : Type
  [ft : Fintype I]
  s : I → Γ(H,⊤)
  gen : ∀ y : Y, ∃ b, Generates H (s b) y trivial
  k : I
  frame : ∀ x, Generates H (s k) (i x) trivial
  w : I → Ω
  one : w k = 1
  ratio : ∀ b, Ratio (spMap ι ≫ i) (s k) (s b) (w b)

theorem Ratio.refl {H : Y.Modules} (x : sp Ω ⟶ Y) (s : Γ(H,⊤)) : Ratio x s s 1 :=
  ⟨1,one_smul _ _,map_one (Scheme.stalkClosedPointTo x).hom⟩

namespace Pencil
local notation "P₁" => ProjectiveLine.line
local notation "j₀" => ProjectiveLine.chart
variable (A : Pencil) (setup : Setup) (i : sp R ⟶ Y) (ι : R →+* Ω)

def single (g : Y ⟶ P₁) (u : R) (he : i ≫ g = atValue u ≫ j₀) : Family i ι where
  H := pb g A.H
  line := (setup.line _).pull g _ A.lineBundle
  I := Bool
  s := fun b => inverseSection (Iso.refl (pb g A.H)) (A.s b)
  gen := by
    intro y
    obtain ⟨b,hb⟩ := A.gen (g y)
    exact ⟨b,pull_generator (Iso.refl (pb g A.H)) (A.s b) y trivial hb⟩
  k := false
  frame := by
    intro x
    apply pull_generator (Iso.refl (pb g A.H)) (A.s false) (i x) trivial
    change Generates A.H (A.s false) ((i ≫ g) x) trivial
    rw [he]
    exact A.frame _
  w := fun b => if b then ι u else 1
  one := rfl
  ratio := by
    intro b
    cases b
    · exact Ratio.refl _ _
    · apply Ratio.inverse (e := Iso.refl (pb g A.H))
      rw [Category.assoc,he,← Category.assoc]
      erw [atValue_map]
      exact A.at_value _

def initial : Family i ι :=
  A.single setup i ι (specZIsTerminal.from Y ≫ atValue (1 : ℤ) ≫ j₀) 1 (by
    rw [← Category.assoc, specZIsTerminal.hom_ext (i ≫ specZIsTerminal.from Y)
        (pull (Int.castRingHom R)),← Category.assoc,atValue_map,map_one])

theorem initial_weights (b : (A.initial setup i ι).I) : (A.initial setup i ι).w b = 1 := by
  change (if (show Bool from b) then ι 1 else 1) = 1
  simp

end Pencil

end RPH.ModelHeight
