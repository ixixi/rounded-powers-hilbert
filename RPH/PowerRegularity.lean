module

public import RPH.RegularCoordinates
public import RPH.GenericCoordinate

@[expose] public section


/-! The affine reconstruction preserves the full relative closedness
statement needed after applying the power map. -/
noncomputable section
open IntermediateField RPH.Constants RPH.Series RPH.Projection RPH.GenericLaurent
open scoped Classical
namespace RPH.RegularConstants
variable {k p l c : ℕ} {a : ℕ → Fin k → ℝ}
  {K E F : Type} [Field K] [NumberField K] [Field E] [Field F]

theorem powered_base (f : LocalFrame a K) (P : Split (f.W c) p l) (ρ : K →+* E)
    (b : Fin p → E) (D : Subfield E) (hi : Function.Injective (phiBase f P ρ b D))
    (j : E →+* F) (ι : D →+* F) (hj : j.comp D.subtype = ι) (N : ℕ)
    (θ : TorusField E f.s l →+* Ambient F f.s l) (hθ : Powered j N θ)
    [Algebra F (Ambient F f.s l)] (hc : ∀ a : F, algebraMap F (Ambient F f.s l) a =
      algebraMap (Functions l F) _ (algebraMap F (Functions l F) a))
    (X : Fin k → Ambient F f.s l) (hx : AlgebraicIndependent F X)
    (he : ∀ i, θ (torusIn (GenericBack.coordinates f P ρ b i)) = X i) :
    (entry hx).comp (changeField k ι) = θ.comp (baseMap _ hi) := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors (Params k D))
  have hm (v : Params k D) :
      (entry hx).comp (changeField k ι) (pol v) = MvPolynomial.aeval X (MvPolynomial.map ι v) := by
    rw [RingHom.comp_apply,change_pol,entry_pol]
  have ht (v : Params k D) : baseMap _ hi (pol v) = torusIn (phiBase f P ρ b D v) :=
    IsFractionRing.lift_algebraMap _ _
  apply MvPolynomial.ringHom_ext
  · intro a
    change (entry hx).comp (changeField k ι) (pol (MvPolynomial.C a)) =
      θ (baseMap _ hi (pol (MvPolynomial.C a)))
    rw [hm,ht,MvPolynomial.map_C,MvPolynomial.aeval_C,phiBase,RingHom.comp_apply,
      MvPolynomial.map_C,GenericBack.substitution,MvPolynomial.eval₂Hom_C,hθ.1]
    rw [hc]
    exact congrArg _ (congrArg _ (DFunLike.congr_fun hj a).symm)
  · intro i
    change (entry hx).comp (changeField k ι) (pol (MvPolynomial.X i)) =
      θ (baseMap _ hi (pol (MvPolynomial.X i)))
    rw [hm,ht,MvPolynomial.map_X,MvPolynomial.aeval_X,phiBase,RingHom.comp_apply,
      MvPolynomial.map_X,GenericBack.substitution,MvPolynomial.eval₂Hom_X',he]

theorem regular_after_power (f : LocalFrame a K) : RegularAfterPower f := by
  intro c _ hg p l P E _ _ ρ b D _ hi j hj N hN θ hθ
  let F := AlgebraicClosure D
  let B := Functions l F
  let A := Ambient F f.s l
  let _ : Algebra F A := ((algebraMap B A).comp (algebraMap F B)).toAlgebra
  let _ := IsScalarTower.of_algebraMap_eq (R := F) (S := B) (A := A) fun _ => rfl
  let _ : Countable F := closure_countable D
  let _ : Countable B := functions_countable l F
  let ι := (algebraMap F B).comp (j.comp ρ)
  let _ : CharZero B := charZero_of_injective_ringHom ι.injective
  let Y := Image.overFieldAt f P.π c N ι
  obtain ⟨hy,ht⟩ := projected f hg P ι hN
  obtain ⟨hx,he⟩ := GenericCoordinate.recovered P (j.comp ρ) (j ∘ b) Y hy
  exact ⟨entry hx,closed_entry hx he ht,powered_base f P ρ b D hi j _ hj N θ hθ (fun _ => rfl) _ hx
    (powered_coordinates f P ρ b j N θ hθ)⟩

end RPH.RegularConstants
