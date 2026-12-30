module

public import RPH.HeightBigGlue
public import RPH.HeightBigGlueFrame

@[expose] public section


/-! A family of regular sections generating on a two-open cover. -/
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry OAI.NumberTheory.Vojta
open scoped Classical
namespace RPH.ModelHeight.Glue.Frames
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {X : Scheme.{0}} (F : Frames X)

def Available : Prop := ∀ i, F.Regular (U := ⊤) (fun x => F.v i x.val)

variable (h : F.Available)
def sectionOf (i : Bool) : Γ(F.bundle,⊤) :=
  ⟨fun x => F.v i x.val,h i⟩

theorem free (i : Bool) : FreeOn (F.sectionOf h i) (F.chart i) := by
  intro U hU
  constructor
  · intro r s he
    apply TopCat.Presheaf.section_ext X.sheaf
    intro x hx
    apply (F.unit i x (hU hx)).mul_right_cancel
    exact congrArg (fun t : Γ(F.bundle,U) => t.val ⟨x,hx⟩) he
  · intro t
    obtain ⟨r,hr⟩ := F.represent i hU t.val t.property
    refine ⟨r,Subtype.ext ?_⟩
    exact funext fun x => (hr x.val x.property).symm

include h in
theorem isLine : IsLine F.bundle := by
  intro x
  obtain ⟨i,hi⟩ := F.cover x
  exact ⟨_,hi,trivialization _ _ (F.free h i)⟩

theorem gen (x : X) : ∃ i, Generates F.bundle (F.sectionOf h i) x trivial := by
  obtain ⟨i,hi⟩ := F.cover x
  exact ⟨i,generator _ _ (F.free h i) x hi⟩

theorem relation (i j : Bool) (a : Γ(X,F.chart i))
    (ha : ∀ y (hy : y ∈ F.chart i), F.v j y = X.presheaf.germ _ y hy a * F.v i y)
    (x : X) (hx : x ∈ F.chart i) :
    germ F.bundle (F.sectionOf h j) x trivial =
      X.presheaf.germ _ x hx a • germ F.bundle (F.sectionOf h i) x trivial := by
  let p : F.chart i ⟶ ⊤ := homOfLE le_top
  have he : sec (F.sectionOf h j) (F.chart i) = a • sec (F.sectionOf h i) (F.chart i) := by
    exact Subtype.ext (funext fun y => ha y.val y.property)
  exact (F.bundle.presheaf.germ_res_apply p x hx (F.sectionOf h j)).symm.trans
    ((congrArg (F.bundle.presheaf.germ _ x hx) he).trans
    (((presheaf F.bundle).germ_smul x _ hx a (sec (F.sectionOf h i) _)).trans
      (congrArg (X.presheaf.germ _ x hx a • ·)
        (F.bundle.presheaf.germ_res_apply p x hx (F.sectionOf h i)))))

end RPH.ModelHeight.Glue.Frames
