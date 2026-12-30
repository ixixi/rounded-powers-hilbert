module

public import RPH.PointFraction
public import RPH.ConstantDescent

@[expose] public section


/-! Descent to the field of definition in the translated chart. -/
noncomputable section
open IntermediateField RPH.Constants RPH.Projection RPH.GenericBack
  RPH.GeometricField RPH.RegularConstants
open scoped Classical
namespace RPH.Pointwise
variable {s k p l c : ℕ} {K B : Type} [Field K] [NumberField K] [Field B]
  {W : Submodule K (Fin k → K)} {a : Fin k → ℝ}

theorem complex_independent (ι : K →+* ℂ) (Y : Fin p → Functions s K)
    (hy : AlgebraicIndependent K Y) :
    AlgebraicIndependent ℂ (fun i => changeField s ι (Y i)) := by
  let Z i := changeField s ι (Y i)
  let U := LinearMap.ker (MvPolynomial.aeval Z : Params p ℂ →ₐ[ℂ] _).toLinearMap
  by_contra h
  rw [algebraicIndependent_iff_injective_aeval,injective_iff_map_eq_zero] at h
  push Not at h
  obtain ⟨P,hP,hne⟩ := h
  have hact (Q : Params p ℂ) (hq : Q ∈ U) (σ : ℂ ≃+* ℂ) (hσ : ∀ a, σ (ι a) = ι a) :
      ∃ R ∈ U, ∀ i, coeffMap p R i = σ (coeffMap p Q i) := by
    refine ⟨MvPolynomial.map σ.toRingHom Q,?_,fun i => ?_⟩
    · change MvPolynomial.aeval Z Q = 0 at hq
      have hh := change_eval σ.toRingHom Z Q
      rw [hq,map_zero,show (fun i => changeField s σ.toRingHom (Z i)) = Z from
        funext fun i => stable_after_change hσ (Y i)] at hh
      exact hh.symm
    · simp [coeffMap,MvPolynomial.coeff_map]
  obtain ⟨q,hq,hne,hc⟩ := descend_vector ι (coeffMap p) MvPolynomial.support
    (fun _ _ => MvPolynomial.mem_support_iff) (fun _ => MvPolynomial.support_eq_empty.mp)
    U ⊥ hact ⟨P,hP,by simpa using hne⟩
  obtain ⟨r,rfl⟩ := unmap ι q hc
  have hr : MvPolynomial.aeval Y r = 0 := by
    apply (changeField s ι).injective
    rw [change_eval,map_zero]
    exact hq
  exact hne (by simp [(algebraicIndependent_iff.mp hy r hr)])

theorem reflect (P : Split W p l) (σ : K →+* ℂ) (ι : K →+* B) (b : Fin p → K)
    (Y : Fin p → Functions s K) (U : Fin p → Functions s B)
    (hU : (fun j => changeField s ι (Y j)) = U) (Z : Fin l → B) :
    let A := Functions s B
    let _ : Algebra K A := ((algebraMap B A).comp ι).toAlgebra
    let X := recover P ((algebraMap B A).comp ι)
      (fun j => U j + algebraMap B A (ι (b j))) (algebraMap B A ∘ Z)
    Good K X → RegularMap (fun i => changeField s σ (Y i)) := by
  intro A alg X h
  let _ := ι.toAlgebra
  let _ : Algebra K A := alg
  let _ : SMul K A := alg.toSMul
  let _ : SMul B A := (inferInstance : Algebra B A).toSMul
  let _ := IsScalarTower.of_algebraMap_eq (R := K) (S := B) (A := A) fun _ => rfl
  let _ : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  let T := adjoin K (Set.range Y)
  let V := adjoin K (Set.range X)
  let S := adjoin B (Set.range U)
  let φ : Functions s K →ₐ[K] A :=
    { changeField s ι with commutes' := change_scalar ι }
  have hu : AlgebraicIndependent K U := extract P (RingHom.id K) b U (algebraMap B A ∘ Z) h.1
  have hyK : AlgebraicIndependent K Y := AlgebraicIndependent.of_comp (f := φ)
    (show AlgebraicIndependent K (φ ∘ Y) from by rw [show φ ∘ Y = U from hU]; exact hu)
  have hInd := complex_independent σ Y hyK
  by_contra hb
  obtain ⟨_,x,hx,hne⟩ := field_descent σ Y hInd hb
  have hφ : φ ∘ Y = U := hU
  have hy : T.map φ ≤ V := by
    rw [show T = adjoin K (Set.range Y) from rfl,adjoin_map,← Set.range_comp,hφ]
    apply adjoin_le_iff.mpr
    rintro _ ⟨j,rfl⟩
    have hm : U j + algebraMap B A (ι (b j)) ∈ V := by
      rw [← GenericCoordinate.projected P ((algebraMap B A).comp ι)
        (fun j => U j + algebraMap B A (ι (b j))) (algebraMap B A ∘ Z) j]
      exact V.sum_mem (fun i _ => V.mul_mem (V.algebraMap_mem _)
        (subset_adjoin K (Set.range X) (Set.mem_range_self i)))
    have hn : algebraMap B A (ι (b j)) ∈ V := V.algebraMap_mem _
    simpa only [add_sub_cancel_right] using! V.sub_mem hm hn
  have he : V ≤ S.restrictScalars K := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    apply S.add_mem
    · apply S.sum_mem
      intro j _
      apply S.mul_mem (S.algebraMap_mem _)
      exact S.add_mem (subset_adjoin B _ (Set.mem_range_self j)) (S.algebraMap_mem _)
    exact S.sum_mem (fun _ _ => S.mul_mem (S.algebraMap_mem _) (S.algebraMap_mem _))
  let g : T →+* V := (φ.toRingHom.comp T.val.toRingHom).codRestrict V
    (fun y => hy ⟨y,y.property,rfl⟩)
  have hV : φ x ∈ V := h.2 (φ x) (hx.ringHom_of_comp_eq g φ.toRingHom g.injective rfl)
  apply hne
  apply descend_mem σ hInd
  apply transfer_mem ι σ Y
  rw [hU]
  exact he hV

end RPH.Pointwise
