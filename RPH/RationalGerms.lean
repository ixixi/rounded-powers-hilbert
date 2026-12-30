module

public import RPH.SeriesSpec

@[expose] public section


/-! Restriction to the subfield whose germs have representatives over
the smaller coefficient field. -/
noncomputable section
open Filter RPH.Parameters RPH.GenericGerms
open scoped Classical
namespace RPH.Series
variable {k : ℕ} {K L E : Type} [Field K] [Field L] [Field E]

theorem point_injective (σ : K →+* L) : Function.Injective (point σ) := by
  intro x y
  induction x using Germ.inductionOn with
  | h a =>
    induction y using Germ.inductionOn with
    | h b =>
      intro h
      have he : (σ ∘ a) =ᶠ[atTop] (σ ∘ b) := Germ.coe_eq.mp h
      exact Germ.coe_eq.mpr (he.mono fun _ e => σ.injective e)

theorem point_unit (σ : K →+* L) {x : Sequences K} (h : IsUnit (point σ x)) :
    IsUnit x := by
  induction x using Germ.inductionOn with
  | h a =>
    apply unit_of_nonzero
    have hn := unit_nonzero (x := σ ∘ a) h
    exact hn.mono fun n he => fun e => he (by simp [e])

def descended (σ : K →+* L) (φ : E →+* Sequences L) : Subfield E where
  __ := (point σ).range.comap φ
  inv_mem' := by
    intro x hx
    change φ x ∈ (point σ).range at hx
    change φ x⁻¹ ∈ (point σ).range
    by_cases hz : x = 0
    · simp [hz]
    obtain ⟨y,hy⟩ := hx
    have hu := point_unit σ (x := y) (by rw [hy]; exact (isUnit_iff_ne_zero.mpr hz).map φ)
    obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hu
    refine ⟨v,?_⟩
    apply ((isUnit_iff_ne_zero.mpr hz).map φ).mul_right_inj.mp
    rw [← map_mul,mul_inv_cancel₀ hz,map_one,← hy,← map_mul,hv,map_one]

def smaller (σ : K →+* L) (φ : E →+* Sequences L) :
    descended σ φ →+* Sequences K :=
  (RingEquiv.ofLeftInverse (f := point σ) (Function.leftInverse_invFun (point_injective σ))).symm.toRingHom.comp
    ((φ.comp (descended σ φ).subtype).codRestrict (point σ).range fun x => x.property)

theorem smaller_spec (σ : K →+* L) (φ : E →+* Sequences L) (x : descended σ φ) :
    point σ (smaller σ φ x) = φ x.val := by
  let e := RingEquiv.ofLeftInverse (f := point σ) (Function.leftInverse_invFun (point_injective σ))
  exact congrArg Subtype.val (e.apply_symm_apply ⟨φ x.val,x.property⟩)

theorem smaller_lift (σ : K →+* L) (φ : E →+* Sequences L) {x : E} {y : Sequences K}
    (h : φ x = point σ y) : ∃ a, smaller σ φ a = y := by
  refine ⟨⟨x,show φ x ∈ (point σ).range from ⟨y,h.symm⟩⟩,point_injective σ ?_⟩
  rw [smaller_spec]
  exact h

theorem zEval_C (φ : E →+* Sequences L) (z : ℕ → Fin k → ℤ) (a : E) :
    zEval φ z (MvPolynomial.C a) = φ a := by
  rw [zEval,RingHom.comp_apply,mv_C]
  generalize φ a = x
  exact Germ.inductionOn x fun b => Germ.coe_eq.mpr
    (Eventually.of_forall fun n => MvPolynomial.eval_C (b n))

theorem zEval_X (φ : E →+* Sequences L) (z : ℕ → Fin k → ℤ) (i : Fin k) :
    zEval φ z (MvPolynomial.X i) = emit L (fun n => (z n i : L)) := by
  rw [zEval,RingHom.comp_apply,mv_X]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun n => MvPolynomial.eval_X _)

theorem smaller_eval (σ : K →+* L) (φ : E →+* Sequences L) (z : ℕ → Fin k → ℤ)
    (p : Params k (descended σ φ)) :
    point σ (zEval (smaller σ φ) z p) =
      zEval φ z (MvPolynomial.map (descended σ φ).subtype p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.map_C,zEval_C,zEval_C,smaller_spec]
    rfl
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp,MvPolynomial.map_X,zEval_X,zEval_X]
    exact congrArg (_ * ·) (Germ.coe_eq.mpr (Eventually.of_forall fun n => map_intCast σ _))

theorem smaller_dominates (σ : K →+* L) (φ : E →+* Sequences L) {z : ℕ → Fin k → ℤ}
    (hz : dominates φ z) : dominates (smaller σ φ) z := by
  intro p
  have hn := MvPolynomial.map_injective (descended σ φ).subtype
    (descended σ φ).subtype_injective |>.ne (nonZeroDivisors.ne_zero p.property)
  rw [map_zero] at hn
  apply point_unit σ
  rw [smaller_eval]
  exact hz ⟨_,mem_nonZeroDivisors_iff_ne_zero.mpr hn⟩

end RPH.Series
