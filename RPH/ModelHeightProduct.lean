module

public import RPH.ModelHeightFamily
public import RPH.HeightBigTensor

@[expose] public section


/-! Segre coordinates for a finite product of projective lines,
including the empty product. -/
noncomputable section
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Family.ft
variable {Y : Scheme.{0}} {R Ω E : Type} [CommRing R] [Field Ω] [Field E]
    {i : sp R ⟶ Y} {ι : R →+* Ω}

def Family.product (F G : Family i ι) (setup : Setup) : Family i ι where
  H := tensor F.H G.H
  line := (setup.line _).tensor_line _ _ F.line G.line
  I := F.I × G.I
  s := fun b => tensorSection (F.s b.1) (G.s b.2)
  gen := by
    intro y
    obtain ⟨b,hb⟩ := F.gen y
    obtain ⟨c,hc⟩ := G.gen y
    exact ⟨(b,c),tensor_generates setup F.line G.line hb hc⟩
  k := (F.k,G.k)
  frame := fun x => tensor_generates setup F.line G.line (F.frame x) (G.frame x)
  w := fun b => F.w b.1 * G.w b.2
  one := by rw [F.one,G.one,one_mul]
  ratio := fun b => (F.ratio b.1).tensor (G.ratio b.2)

def realizes (F : Family i ι) (κ : E →+* Ω) (W : Finset Ω) : Prop :=
  (∀ b, ∃ z, κ z = F.w b) ∧ ∀ w ∈ W, ∃ b, F.w b = w

theorem realizes.product {F G : Family i ι} (setup : Setup) {κ : E →+* Ω} {W W' : Finset Ω}
    (h : realizes F κ W) (h' : realizes G κ W') :
    realizes (F.product G setup) κ (W ∪ W') := by
  constructor
  · intro b
    change ∃ z, κ z = F.w b.1 * G.w b.2
    obtain ⟨r,hr⟩ := h.1 b.1
    obtain ⟨s,hs⟩ := h'.1 b.2
    exact ⟨r*s,by rw [map_mul,hr,hs]⟩
  · intro w hw
    rcases Finset.mem_union.mp hw with hw | hw
    · obtain ⟨b,rfl⟩ := h.2 w hw
      exact ⟨(b,G.k),show F.w b * G.w G.k = _ by rw [G.one,mul_one]⟩
    · obtain ⟨b,rfl⟩ := h'.2 w hw
      exact ⟨(F.k,b),show F.w F.k * G.w b = _ by rw [F.one,one_mul]⟩

local notation "P₁" => ProjectiveLine.line
local notation "j₀" => ProjectiveLine.chart
variable (A : Pencil) (setup : Setup) (i : sp R ⟶ Y) (ι : R →+* Ω) (κ : E →+* Ω)

include A setup in
theorem finite_family (W : Finset Ω)
    (hW : ∀ w ∈ W, ∃ z, κ z = w)
    (h : ∀ w ∈ W, ∃ (u : R) (q : Y ⟶ P₁), ι u = w ∧ i ≫ q = atValue u ≫ j₀) :
    ∃ F : Family i ι, realizes F κ W := by
  induction W using Finset.induction_on with
  | empty =>
    exact ⟨A.initial setup i ι,fun b => ⟨1,(map_one κ).trans (A.initial_weights setup i ι b).symm⟩,
      fun w hw => (Finset.notMem_empty w hw).elim⟩
  | @insert w W hw ih =>
    obtain ⟨F,hF⟩ := ih (fun w hw => hW w (Finset.mem_insert_of_mem hw))
      (fun w hw => h w (Finset.mem_insert_of_mem hw))
    obtain ⟨u,q,hu,hq⟩ := h w (Finset.mem_insert_self _ _)
    let G := A.single setup i ι q u hq
    have hG : realizes G κ {w} := by
      constructor
      · intro b
        change Bool at b
        cases b with
        | false => exact ⟨1,map_one κ⟩
        | true =>
          obtain ⟨z,hz⟩ := hW w (Finset.mem_insert_self _ _)
          exact ⟨z,hz.trans hu.symm⟩
      · intro t ht
        exact ⟨true,hu.trans (Finset.mem_singleton.mp ht).symm⟩
    exact ⟨G.product F setup,by simpa only [Finset.singleton_union] using hG.product setup hF⟩

end RPH.ModelHeight
