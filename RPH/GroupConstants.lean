module

public import RPH.GroupEarlier
public import RPH.GroupLine

@[expose] public section


/-! Passage from the complex line to the algebraic closure of the
preceding rational function field. The new indeterminate is unchanged. -/
noncomputable section
open Polynomial
open scoped Classical
namespace RPH.Joint
variable {K I : Type} [Field K] {n : ℕ}

theorem extend_constants (j : K →+* ℂ) :
    ∃ g : RatFunc K →+* RatFunc ℂ,
      g RatFunc.X = RatFunc.X ∧ g.comp RatFunc.C = RatFunc.C.comp j := by
  let m := (algebraMap ℂ[X] (RatFunc ℂ)).comp (mapRingHom j)
  have hi : Function.Injective m := (RatFunc.algebraMap_injective ℂ).comp
    (Polynomial.map_injective _ j.injective)
  refine ⟨IsFractionRing.lift hi,?_,RingHom.ext fun x => ?_⟩
  · rw [← RatFunc.algebraMap_X,IsFractionRing.lift_algebraMap]
    simp [m,RatFunc.algebraMap_X]
  rw [RingHom.comp_apply,← RatFunc.algebraMap_C,IsFractionRing.lift_algebraMap]
  simp [m,RatFunc.algebraMap_C]

theorem constant_embedding (n : ℕ) :
    ∃ j : AlgebraicClosure (Functions n ℚ) →+* ℂ,
      AlgebraicIndependent ℚ (fun i : Fin n =>
        j (algebraMap (Functions n ℚ) _ (param i))) := by
  obtain ⟨x,hx⟩ := independent_constants n
  let w : Params n ℚ →+* ℂ := (MvPolynomial.aeval x).toRingHom
  have hw : Function.Injective w := hx
  let f : Functions n ℚ →+* ℂ := IsFractionRing.lift hw
  let _ := f.toAlgebra
  let j : AlgebraicClosure (Functions n ℚ) →ₐ[Functions n ℚ] ℂ := IsAlgClosed.lift
  have he (i : Fin n) : j (algebraMap (Functions n ℚ) _ (param i)) = x i := by
    rw [j.commutes]
    change f (param i) = _
    rw [param,show f = IsFractionRing.lift hw from rfl,IsFractionRing.lift_algebraMap]
    exact MvPolynomial.aeval_X _ _
  exact ⟨j.toRingHom,(funext he).symm ▸ hx⟩

theorem geometric_constants [Fintype I] (h : Geometric) (hn : 2 ≤ n+1)
    (c b : Fin n → ℤ) (hc : ∀ i, c i ≠ 0) (a t : ℤ) (ha : a ≠ 0)
    (u : I → ℤ) (hu : Function.Injective u) :
    let L := AlgebraicClosure (Functions n ℚ)
    let v := fun i : Fin n => (c i : L) * algebraMap (Functions n ℚ) L (param i) + b i
    Function.Surjective (blocks fun i =>
      (Critical.form (n+1) v).map RatFunc.C +
        C ((a : RatFunc L) * RatFunc.X + (t : RatFunc L) + (u i : RatFunc L))) := by
  intro L v
  obtain ⟨j,hj⟩ := constant_embedding n
  obtain ⟨g,hx,hg⟩ := extend_constants j
  have hi : AlgebraicIndependent ℚ (fun i => j (v i)) := by
    simp only [v,map_add,map_mul,map_intCast]
    exact Critical.affine_independent _ hj c b hc
  let P (i : I) := (Critical.form (n+1) v).map RatFunc.C +
    C ((a : RatFunc L) * RatFunc.X + (t : RatFunc L) + (u i : RatFunc L))
  let Q (i : I) := (Critical.form (n+1) (fun l => j (v l))).map RatFunc.C +
    C ((a : RatFunc ℂ) * RatFunc.X + (t : RatFunc ℂ) + (u i : RatFunc ℂ))
  have he : (fun i => (P i).map g) = Q := by
    funext i
    unfold P Q
    rw [Polynomial.map_add,Polynomial.map_map,hg,← Polynomial.map_map,Critical.form_map,map_C]
    simp only [map_add,map_mul,map_intCast,hx]
  exact descend_blocks P g (Eq.mpr (congrArg (fun q => Function.Surjective (blocks q)) he)
    (h _ hn _ _ hi a t ha _ hu))

end RPH.Joint
