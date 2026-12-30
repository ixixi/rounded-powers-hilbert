module

public import RPH.ModelHeightAvoid
public import RPH.ModelHeightUnit
public import RPH.HeightBigPower
public import RPH.HeightBigFrame

@[expose] public section


/-! Lift regular functions locally at points of the generic fibre.
An integral lift bounds the value at an extended point. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.ModelHeight.Fibre Topology TopologicalSpace
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K : Type} [Field K] [NumberField K] {X Y : Scheme.{0}}

theorem lift_open (j : X ⟶ Y) [IsPreimmersion j]
    {U : X.Opens} {x : X} (hx : x ∈ U) (a : Γ(X,U)) :
    ∃ (W : Y.Opens) (_ : j x ∈ W) (hW : j ⁻¹ᵁ W ≤ U) (b : Γ(Y,W)),
      ∀ z (hz : j z ∈ W), j.stalkMap z (Y.presheaf.germ W _ hz b) =
        X.presheaf.germ U _ (hW hz) a := by
  obtain ⟨c,hc⟩ := j.stalkMap_surjective x (X.presheaf.germ U x hx a)
  obtain ⟨B,_,hB,b,rfl⟩ := Y.presheaf.exists_le_germ_eq c (show j x ∈ ⊤ from trivial)
  rw [j.germ_stalkMap_apply] at hc
  obtain ⟨T,hT,i,k,he⟩ := X.presheaf.germ_eq x hB hx _ _ hc
  obtain ⟨A,hA,h⟩ := j.isEmbedding.isInducing.isOpen_iff.mp T.isOpen
  let W : Y.Opens := ⟨A ∩ B,hA.inter B.isOpen⟩
  let l : W ⟶ B := homOfLE (show W ≤ B from fun _ p => p.2)
  have hw : j ⁻¹ᵁ W ≤ T := by
    intro z hz
    exact (show z ∈ (T : Set X) from h ▸ (show z ∈ j ⁻¹' A from hz.1))
  refine ⟨W,⟨?_,hB⟩,hw.trans k.le,Y.presheaf.map l.op b,?_⟩
  · change x ∈ j ⁻¹' A
    rw [h]
    exact hT
  intro z hz
  have ht := congrArg (X.presheaf.germ T z (hw hz)) he
  erw [X.presheaf.germ_res_apply,X.presheaf.germ_res_apply] at ht
  rw [Y.presheaf.germ_res_apply,j.germ_stalkMap_apply]
  exact ht

omit [NumberField K] in
theorem restrict_value (j : X ⟶ Y) (p : sp K ⟶ X)
    {W : Y.Opens} (hp : ∀ x, (p ≫ j) x ∈ W) (b : Γ(Y,W)) :
    restrictToAffine (p ≫ j) hp b =
      evalAt p (j.stalkMap _ (Y.presheaf.germ W _ (hp (IsLocalRing.closedPoint K)) b)) := by
  let f := p ≫ j
  have h : spMap (RingHom.id K) ≫ f = f := by
    change Spec.map (𝟙 _) ≫ _ = _
    rw [Spec.map_id,Category.id_comp]
  have he (g : sp K ⟶ Y) (hg : supp g ∈ W) (e : g = f) :
      scalar (evalAt g) W hg b = scalar (evalAt f) W (hp _) b := by
    subst g
    rfl
  have h₁ := (restrictToAffine_eval (p ≫ j) hp (RingHom.id K) b).symm.trans
    (he _ _ h)
  change restrictToAffine (p ≫ j) hp b = scalar (evalAt (p ≫ j)) W (hp _) b at h₁
  rw [h₁]
  change Scheme.stalkClosedPointTo (p ≫ j) _ = _
  rw [Scheme.stalkClosedPointTo_comp]
  rfl

theorem extension_lift (j : X ⟶ Y) (p : sp K ⟶ X) (v : FinitePlace K)
    (y : sp (Ov v.maximalIdeal) ⟶ Y)
    (hy : spMap (Ov v.maximalIdeal).subtype ≫ y =
      spMap (algebraMap K (Kv v.maximalIdeal)) ≫ p ≫ j)
    (W : Y.Opens) (hw : supp y ∈ W) :
    ∃ hp : j (supp p) ∈ W, ∀ b : Γ(Y,W),
      v (evalAt p (j.stalkMap _ (Y.presheaf.germ W _ hp b))) ≤ 1 := by
  let w := v.maximalIdeal
  let g := algebraMap K (Kv w)
  have hy' (x) : y x ∈ W := ((IsLocalRing.specializes_closedPoint x).map y.continuous).mem_open
    W.isOpen hw
  have hp (x) : (p ≫ j) x ∈ W := by
    rw [Subsingleton.elim x (supp (spMap g))]
    change supp (spMap g ≫ p ≫ j) ∈ W
    rw [← hy]
    exact hy' _
  refine ⟨hp _,fun b => ?_⟩
  have he (f : sp (Kv w) ⟶ Y) (hf : supp f ∈ W) (e : f = spMap g ≫ p ≫ j) :
      scalar (evalAt f) W hf b = scalar (evalAt (spMap g ≫ p ≫ j)) W (hp _) b := by
    subst f
    rfl
  have h₁ := (restrictToAffine_eval y hy' (Ov w).subtype b).symm.trans
    ((he _ _ hy).trans (restrictToAffine_eval (p ≫ j) hp g b))
  erw [← restrict_value j p hp b, ← FinitePlace.mk_maximalIdeal v]
  apply finite_le_one
  change valV w (g (restrictToAffine (p ≫ j) hp b)) ≤ 1
  rw [← h₁]
  exact (restrictToAffine y hy' b).property

end RPH.ModelHeight
