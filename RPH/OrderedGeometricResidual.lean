module

public import RPH.OrderedGeometricGeneric

@[expose] public section


/-! The remaining coefficients are affine coordinates after fixing the
initial coefficients at a geometric generic point. -/
noncomputable section
open MvPolynomial
namespace RPH.Ordered.Geometric
variable {d s : ℕ} {S : Type} [Field S]

abbrev Residual (d s : ℕ) (S : Type) [Field S] :=
  MvPolynomial {i : Fin s // d ≤ i.val} S

abbrev first (hd : d ≤ s) : Params d ℂ →+* Params s ℂ :=
  (rename (Fin.castLE hd)).toRingHom

def freeze (_hd : d ≤ s) (j : Params d ℂ →+* S) : Params s ℂ →+* Residual d s S :=
  eval₂Hom (C.comp (j.comp C))
    (fun i => if h : i.val < d then C (j (X ⟨i.val,h⟩)) else X ⟨i,le_of_not_gt h⟩)

theorem freeze_C (hd : d ≤ s) (j : Params d ℂ →+* S) (r : ℂ) :
    freeze hd j (C r) = C (j (C r)) := eval₂Hom_C _ _ _

theorem freeze_X (hd : d ≤ s) (j : Params d ℂ →+* S) (i : Fin s) :
    freeze hd j (X i) =
      if h : i.val < d then C (j (X ⟨i.val,h⟩)) else X ⟨i,le_of_not_gt h⟩ := by
  simp [freeze]

theorem remaining (hd : d ≤ s) (j : Params d ℂ →+* S) :
    Square (first hd) j (freeze hd j) C := by
  constructor
  · apply MvPolynomial.ringHom_ext
    · intro r
      simp [first,freeze_C]
    intro i
    simp [first,freeze_X,i.isLt]
  · intro Z _ f g h
    let t : Residual d s S →+* Z := eval₂Hom g (fun i => f (X i.val))
    refine ⟨t,?_,RingHom.ext (fun _ => ?_)⟩
    · apply MvPolynomial.ringHom_ext
      · intro r
        have e := DFunLike.congr_fun h (C r)
        simpa [t,first,freeze_C] using e.symm
      intro i
      rw [RingHom.comp_apply,freeze_X]
      split
      · next hi =>
        have e := DFunLike.congr_fun h (X ⟨i.val,hi⟩)
        simpa [t,first] using e.symm
      · simp [t]
    · exact eval₂Hom_C _ _ _
  intro Z _ f g h1 h2
  apply MvPolynomial.ringHom_ext (fun r => DFunLike.congr_fun h2 r)
  rintro ⟨i,hi⟩
  simpa [freeze_X,not_lt_of_ge hi] using DFunLike.congr_fun h1 (X i)

theorem residual_injective (hd : d ≤ s) (j : Params d ℂ →+* S)
    (hj : letI := j.toAlgebra; Algebra.IsAlgebraic (Params d ℂ) S)
    {Z : Type} [CommRing Z] (φ : Residual d s S →+* Z)
    (h : Function.Injective (φ.comp (freeze hd j))) : Function.Injective φ := by
  let _ := j.toAlgebra
  have : Algebra.IsAlgebraic (Params d ℂ) S := hj
  let _ := (freeze hd j).toAlgebra
  have alg (a : Residual d s S) : IsAlgebraic (Params s ℂ) a := by
    induction a using MvPolynomial.induction_on with
    | C r =>
      exact IsAlgebraic.ringHom_of_comp_eq (first hd) C
        (Algebra.IsAlgebraic.isAlgebraic (R := Params d ℂ) r)
        (rename_injective _ (Fin.castLE_injective hd)) (remaining hd j).comm
    | add a b ha hb => exact ha.add hb
    | mul_X a i ha =>
      apply ha.mul
      have he : algebraMap (Params s ℂ) (Residual d s S) (X i.val) = X i := by
        change freeze hd j _ = _
        rw [freeze_X,dite_eq_right (not_lt_of_ge i.property)]
      rw [← he]
      exact (isIntegral_algebraMap).isAlgebraic
  apply (injective_iff_map_eq_zero φ).mpr
  intro a ha
  by_contra hne
  obtain ⟨r,hr,b,hb⟩ := (alg a).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hne)
  apply hr
  apply h
  change φ (algebraMap (Params s ℂ) (Residual d s S) r) = _
  rw [hb,map_mul,ha,zero_mul,map_zero]

end RPH.Ordered.Geometric
