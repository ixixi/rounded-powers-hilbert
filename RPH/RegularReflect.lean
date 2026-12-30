module

public import RPH.RegularExtract

@[expose] public section


/-! A single translated chart detects the original condition, even after
a further extension of the complex constants. -/
noncomputable section
open IntermediateField RPH.Constants RPH.Projection RPH.GenericBack
  RPH.GeometricField
open scoped Classical
namespace RPH.RegularConstants

variable {s k p l c : ℕ} {K B : Type} [Field K] [NumberField K] [Field B]
  {W : Submodule K (Fin k → K)} {a : Fin k → ℝ}

theorem reflect (P : Split W p l) (σ : K →+* ℂ) (ι : ℂ →+* B) (b : Fin p → ℂ)
    (Y : Fin p → Functions s K) (U : Fin p → Functions s B)
    (hU : (fun j => changeField s (ι.comp σ) (Y j)) = U) (Z : Fin l → B) :
    let A := Functions s B
    let _ : Algebra ℂ A := ((algebraMap B A).comp ι).toAlgebra
    let X := recover P ((algebraMap B A).comp (ι.comp σ))
      (fun j => U j + algebraMap B A (ι (b j))) (algebraMap B A ∘ Z)
    AlgebraicIndependent ℂ X → RelClosed (adjoin ℂ (Set.range X)) A →
      RegularMap (fun i => changeField s σ (Y i)) := by
  intro A alg X hx hr
  let _ := ι.toAlgebra
  let _ : Algebra ℂ A := alg
  let _ : SMul ℂ A := (alg.toSMul)
  let _ : SMul B A := (inferInstance : Algebra B A).toSMul
  let _ := IsScalarTower.of_algebraMap_eq (R := ℂ) (S := B) (A := A) fun _ => rfl
  let _ : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  let Y₀ j := changeField s σ (Y j)
  let T := adjoin ℂ (Set.range Y₀)
  let V := adjoin ℂ (Set.range X)
  let S := adjoin B (Set.range U)
  let φ : Functions s ℂ →ₐ[ℂ] A :=
    { changeField s ι with commutes' := change_scalar ι }
  have hφ : φ ∘ Y₀ = U := by
    rw [← hU]
    exact funext fun j => change_comp σ ι (Y j)
  have hu : AlgebraicIndependent ℂ U :=
    extract P σ b U (algebraMap B A ∘ Z) hx
  refine ⟨AlgebraicIndependent.of_comp (f := φ) (by rw [hφ]; exact hu),?_⟩
  have hy : T.map φ ≤ V := by
    rw [show T = adjoin ℂ (Set.range Y₀) from rfl,adjoin_map,← Set.range_comp,hφ]
    apply adjoin_le_iff.mpr
    rintro _ ⟨j,rfl⟩
    have hm : U j + algebraMap B A (ι (b j)) ∈ V := by
      rw [← GenericCoordinate.projected P ((algebraMap B A).comp (ι.comp σ))
        (fun j => U j + algebraMap B A (ι (b j))) (algebraMap B A ∘ Z) j]
      exact V.sum_mem (fun i _ => V.mul_mem (V.algebraMap_mem _)
        (subset_adjoin ℂ (Set.range X) (Set.mem_range_self i)))
    have hn : algebraMap B A (ι (b j)) ∈ V := V.algebraMap_mem _
    simpa only [add_sub_cancel_right] using! V.sub_mem hm hn
  have he : V ≤ S.restrictScalars ℂ := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    apply S.add_mem
    · apply S.sum_mem
      intro j _
      apply S.mul_mem (S.algebraMap_mem _)
      exact S.add_mem (subset_adjoin B _ (Set.mem_range_self j)) (S.algebraMap_mem _)
    exact S.sum_mem (fun _ _ => S.mul_mem (S.algebraMap_mem _) (S.algebraMap_mem _))
  intro _ x hx
  let g : T →+* V := (φ.toRingHom.comp T.val.toRingHom).codRestrict V
    (fun y => hy ⟨y,y.property,rfl⟩)
  obtain ⟨v,hv⟩ := hr (φ x) (hx.ringHom_of_comp_eq g φ.toRingHom g.injective rfl)
  apply complex_mem σ ι Y
  rw [hU]
  exact he (show φ x ∈ V from hv ▸ v.property)

end RPH.RegularConstants

