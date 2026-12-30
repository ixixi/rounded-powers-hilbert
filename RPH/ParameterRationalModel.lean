module

public import RPH.ParameterRationalConstants
public import RPH.ParameterRationalDescent

@[expose] public section


/-! Identification of the rational field with the field used in
coefficient specialization. The polynomial variables are preserved. -/
noncomputable section
open Filter RPH.Parameters RPH.Series
open scoped Classical
namespace RPH.ParameterRational

variable {K ι : Type} [Field K] [NumberField K] {x : ℕ → ι → ℚ}
    [(equations x).IsPrime] [(equations (rows K x)).IsPrime]
    {ψ : Func x →+* Sequences ℚ} {φ : Func (rows K x) →+* Sequences K}

theorem model (hψ : Evaluates x ψ) (hφ : Evaluates (rows K x) φ) :
    let σ := algebraMap ℚ K
    let D := descended σ φ
    ((const (rows K x)).fieldRange ⊔ D = ⊤) ∧
    FiniteDimensional D (Func (rows K x)) ∧
    ∃ e : Func x ≃+* D, (∀ z, (e z).val = embed K x z) ∧
      (∀ z, smaller σ φ (e z) = ψ z) := by
  intro σ D
  have he : (embed K x).fieldRange = D := descended_eq hψ hφ
  have hc : (const (rows K x)).fieldRange ⊔ D = ⊤ := by
    rw [← he]
    exact compositum K x
  have hf : (algebraMap D (Func (rows K x))).fieldRange = D := Subfield.fieldRange_subtype D
  have hd : FiniteDimensional D (Func (rows K x)) :=
    finite_compositum (const (rows K x)) (by rw [hf];exact hc)
  let g := (embed K x).codRestrict D (fun z => he ▸ RingHom.mem_fieldRange.mpr ⟨z,rfl⟩)
  have hs : Function.Surjective g := by
    intro w
    have hm : w.val ∈ (embed K x).fieldRange := he.symm ▸ w.property
    obtain ⟨z,hz⟩ := RingHom.mem_fieldRange.mp hm
    exact ⟨z,Subtype.ext hz⟩
  let e := RingEquiv.ofBijective g ⟨g.injective,hs⟩
  refine ⟨hc,hd,e,fun _ => rfl,fun z => point_injective σ ?_⟩
  rw [smaller_spec]
  exact commutes hψ hφ z

theorem transport {k : ℕ} {A B : Type} [Field A] [Field B]
    {u : A →+* Sequences ℚ} {v : B →+* Sequences ℚ}
    (e : A ≃+* B) (he : ∀ z, v (e z) = u z) {F : Family k A} {Q : ℕ → Family k ℚ}
    (h : represents u F Q) :
    represents v (F.map (MvPolynomial.map e.toRingHom)) Q := by
  have hc : (mv k v).comp (MvPolynomial.map e.toRingHom) = mv k u := by
    apply RingHom.ext
    intro p
    rw [RingHom.comp_apply]
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.map_C,mv_C,mv_C]
      exact congrArg _ (he a)
    | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
    | mul_X p i hp => rw [map_mul,map_mul,map_mul,hp,MvPolynomial.map_X,mv_X,mv_X]
  rw [represents,poly_comp,hc]
  exact h

end RPH.ParameterRational
