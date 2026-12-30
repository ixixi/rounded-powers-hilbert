module

public import RPH.ModelHeightRatio
public import RPH.HeightBigPower

@[expose] public section


/-! Linear combinations of sections and scalar evaluations over the
ring of integers, before restriction to the generic fibre. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {Y : Scheme.{0}} {L : Y.Modules} {I Ω : Type} [Field Ω] {y : sp Ω ⟶ Y}
    {s t : Γ(L,⊤)} {w : Ω}

theorem Ratio.scalar (h : Ratio y t s w) (a : Γ(Y,⊤)) :
    Ratio y t (a • s) (Fibre.scalar (Fibre.evalAt y) ⊤ trivial a * w) := by
  obtain ⟨r,hr,rfl⟩ := h
  refine ⟨Y.presheaf.germ ⊤ _ trivial a * r,?_,map_mul _ _ _⟩
  rw [mul_smul,hr]
  exact ((presheaf L).germ_smul _ ⊤ trivial a s).symm

theorem Ratio.sum (s : I → Γ(L,⊤)) (w : I → Ω) (A : Finset I)
    (h : ∀ i ∈ A, Ratio y t (s i) (w i)) :
    Ratio y t (∑ i ∈ A, s i) (∑ i ∈ A, w i) := by
  induction A using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    exact ⟨0,(zero_smul _ _).trans (map_zero (L.presheaf.germ ⊤ _ trivial).hom).symm,
      map_zero (Scheme.stalkClosedPointTo y).hom⟩
  | @insert i A hi ih =>
    obtain ⟨r,hr,he⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨u,hu,hg⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    refine ⟨r+u,?_,?_⟩
    · rw [add_smul,hr,hu]
      exact (map_add (L.presheaf.germ ⊤ _ trivial).hom _ _).symm
    · rw [map_add,he,hg]

theorem scalar_integer {A : Type} [CommRing A] (p : Y ⟶ sp A) (g : A →+* Ω)
    (h : y ≫ p = spMap g) (a : A) :
    Fibre.scalar (Fibre.evalAt y) ⊤ trivial (p.appTop ((Scheme.ΓSpecIso (.of A)).inv a)) = g a := by
  have he : (Scheme.ΓSpecIso (.of A)).inv ≫ p.appTop ≫ Y.presheaf.germ ⊤ _ trivial ≫
      Scheme.stalkClosedPointTo y = CommRingCat.ofHom g := by
    have hv := Scheme.germ_stalkClosedPointTo_Spec (CommRingCat.ofHom g)
    rw [← show y ≫ p = Spec.map (CommRingCat.ofHom g) from h,
        Scheme.stalkClosedPointTo_comp] at hv
    erw [Scheme.Hom.germ_stalkMap_assoc] at hv
    rw [Iso.inv_comp_eq]
    exact hv
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) a

theorem integral_sum {A : Type} [CommRing A] (p : Y ⟶ sp A) (g : A →+* Ω)
    (h : y ≫ p = spMap g) (a : I → A) (f : I → Ω) (S : Finset I)
    (hw : ∀ i ∈ S, ∃ s : Γ(L,⊤), Ratio y t s (f i)) :
    ∃ s : Γ(L,⊤), Ratio y t s (∑ i ∈ S, g (a i) * f i) := by
  choose! s hs using hw
  let r (i : I) := p.appTop ((Scheme.ΓSpecIso (.of A)).inv (a i))
  refine ⟨_,Ratio.sum (fun i => r i • s i) _ S ?_⟩
  intro i hi
  rw [← scalar_integer p g h]
  exact (hs i hi).scalar _

end RPH.ModelHeight
