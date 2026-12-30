module

public import RPH.OrderedGeometricPresentation

@[expose] public section


/-! The inverse maps on the Laurent coordinates, including the rescaling
by a fixed N-th root of minus one and the prescribed-product constraint. -/
noncomputable section
open Polynomial
namespace RPH.Ordered.Geometric
open FreeClosure
variable {s m N : ℕ} {B : Type} [CommRing B] {l : ℂˣ}

def scaled {I : Type} (l : ℂˣ) (v : I → (A s)ˣ) (i : I) : A s :=
  (cunit _ l * v i).val

theorem unscaled [Algebra ℂ B] (f : A s →ₐ[ℂ] B) (l : ℂˣ) (a : (A s)ˣ) :
    f ((cunit _ l * a).val) = ((cunit B l * push f a).val) := by
  rw [← push_val,map_mul,push_cunit]

theorem units_lift (j : ℂ →+* B) (l : ℂˣ) (z : Fin s → B) (hz : ∀ i, IsUnit (z i)) :
    ∃! f : A s →+* B, f.comp (algebraMap ℂ _) = j ∧ f ∘ scaled l Y = z := by
  let _ := j.toAlgebra
  let w (i) := (cunit B l)⁻¹ * (hz i).unit
  let f := atUnits w
  refine ⟨f.toRingHom,⟨RingHom.ext f.commutes,funext fun i => ?_⟩,?_⟩
  · exact (unscaled f l (Y i)).trans (congrArg Units.val
      ((congrArg (cunit B l * ·) (atUnits_Y w i)).trans
        (mul_inv_cancel_left (cunit B l) (hz i).unit)))
  rintro g ⟨hg,h⟩
  let g' : A s →ₐ[ℂ] B := ⟨g,DFunLike.congr_fun hg⟩
  suffices g' = f from congrArg AlgHom.toRingHom this
  apply units_ext
  intro i
  change push g' (Y i) = push (atUnits w) (Y i)
  rw [atUnits_Y]
  apply mul_left_cancel (a := cunit B l)
  apply Units.ext
  rw [← unscaled]
  exact (congrFun h i).trans (congrArg Units.val
    (mul_inv_cancel_left (cunit B l) (hz i).unit)).symm

theorem scaled_prod (l ρ : ℂˣ) (e : Fin (s+1) ≃ Index s) :
    ∏ i, scaled l (lifted s ρ) (e i) = algebraMap ℂ (A s) ↑(l ^ (s+1) * ρ) := by
  rw [Equiv.prod_comp e]
  change (∏ i : Index s, Units.coeHom _ (cunit _ l * fill ρ Y i)) = _
  rw [← map_prod,Finset.prod_mul_distrib,fill_product,Finset.prod_const,Finset.card_univ,
    show Fintype.card (Index s) = s+1 by simp [Index],← map_pow,← map_mul]
  rfl

theorem fixed_lift (j : ℂ →+* B) (l ρ : ℂˣ) (e : Fin (s+1) ≃ Index s)
    (z : Fin (s+1) → B) (hz : ∀ i, IsUnit (z i)) (he : ∏ i, z i = j ↑(l ^ (s+1) * ρ)) :
    ∃! f : A s →+* B, f.comp (algebraMap ℂ _) = j ∧ f ∘ (scaled l (lifted s ρ) ∘ e) = z := by
  let k (i : Fin s) := e.symm (.inl i)
  obtain ⟨f,⟨hf,hk⟩,hu⟩ := units_lift j l (z ∘ k) (fun i => hz _)
  refine ⟨f,⟨hf,?_⟩,?_⟩
  · let v := f ∘ scaled l (lifted s ρ)
    have hv : ∏ i, v i = j ↑(l ^ (s+1) * ρ) := by
      rw [← Equiv.prod_comp e]
      unfold v
      simp only [Function.comp_apply,← map_prod,scaled_prod,← RingHom.comp_apply,hf]
    have ht := (Equiv.prod_comp e.symm z).trans (he.trans hv.symm)
    have h : ∀ i, z (e.symm (Sum.inl i)) = v (.inl i) := fun i => (congrFun hk i).symm
    rw [Fintype.prod_sum_type,Fintype.prod_sum_type] at ht
    simp only [Fintype.prod_unique,h] at ht
    have hd : IsUnit (∏ i, v (.inl i)) := IsUnit.prod_univ_iff.mpr
      (fun i => (h i) ▸ hz _)
    have h' := hd.mul_left_cancel ht
    have hfull : z ∘ e.symm = v := by
      funext i
      cases i with
      | inl i => exact h i
      | inr a => cases a; exact h'
    funext i
    exact (congrFun hfull (e i)).symm.trans (congrArg z (e.symm_apply_apply i))
  rintro g ⟨hg,hg'⟩
  refine hu g ⟨hg,funext fun i => ?_⟩
  have hh := congrFun hg' (k i)
  simp only [Function.comp_apply,k,Equiv.apply_symm_apply] at hh
  exact hh

end RPH.Ordered.Geometric
