module

public import RPH.RegularDescent

@[expose] public section


/-! Recovering the projected test from a translated set of coordinates. -/
noncomputable section
open IntermediateField MvPolynomial RPH.Constants RPH.Projection RPH.GenericBack
  RPH.GenericCoordinate RPH.GeometricField
open scoped Classical
namespace RPH.RegularConstants
variable {s k p l c N : ℕ} {K F A B : Type} [Field K] [NumberField K]
  [Field F] [Field A] [Field B] {W : Submodule K (Fin k → K)}

theorem extract [Algebra F A] (P : Split W p l) (ρ : K →+* F)
    (b : Fin p → F) (Y : Fin p → A) (Z : Fin l → A)
    (h : AlgebraicIndependent F (recover P ((algebraMap F A).comp ρ)
      (fun j => Y j + algebraMap F A (b j)) Z)) :
    AlgebraicIndependent F Y := by
  let θ := (algebraMap F A).comp ρ
  let q := recover P θ (fun j => Y j + algebraMap F A (b j)) Z
  let g : Fin p → Params k F := fun j =>
    (∑ i, C (ρ (P.π (Pi.single i 1) j)) * X i) - C (b j)
  let r : Fin k → Params p F := recover P (C.comp ρ) (fun j => X j + C (b j)) 0
  have hv : (aeval q : Params k F →ₐ[F] A).comp (aeval g) = aeval Y := by
    ext j : 1
    simp only [AlgHom.comp_apply, aeval_X,g,map_sum,map_mul,aeval_C,map_sub]
    exact (congrArg (· - algebraMap F A (b j))
      (GenericCoordinate.projected P θ (fun j => Y j + algebraMap F A (b j)) Z j)).trans
      (add_sub_cancel_right ..)
  have hr : (aeval r : Params k F →ₐ[F] Params p F).comp (aeval g) = AlgHom.id _ _ := by
    ext j : 1
    simp only [AlgHom.comp_apply, aeval_X,g,map_sum,map_mul,aeval_C,map_sub,AlgHom.id_apply]
    exact (congrArg (· - C (b j))
      (GenericCoordinate.projected P (C.comp ρ) (fun j => X j + C (b j) : Fin p → Params p F)
        0 j)).trans (add_sub_cancel_right ..)
  rw [algebraicIndependent_iff_injective_aeval,← hv]
  intro u v e
  have e' := algebraicIndependent_iff_injective_aeval.mp h e
  exact (DFunLike.congr_fun hr u).symm.trans
    ((congrArg (aeval r) e').trans (DFunLike.congr_fun hr v))

theorem complex_independent (ι : ℂ →+* B) (U : Fin p → Functions s ℂ)
    (h : let _ := ((algebraMap B (Functions s B)).comp ι).toAlgebra
         AlgebraicIndependent ℂ (fun i => changeField s ι (U i))) :
    AlgebraicIndependent ℂ U := by
  let _ := ((algebraMap B (Functions s B)).comp ι).toAlgebra
  let φ : Functions s ℂ →ₐ[ℂ] Functions s B :=
    { changeField s ι with commutes' := change_scalar ι }
  exact AlgebraicIndependent.of_comp (f := φ) h

end RPH.RegularConstants

