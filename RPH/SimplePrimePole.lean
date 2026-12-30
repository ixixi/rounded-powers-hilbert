module

public import RPH.SimplePrimePoleInterior
public import RPH.BaseJacobianPole

@[expose] public section


/-! A horizontal interior pole of a reciprocal with squarefree
denominator becomes regular after multiplication by a vanishing
function, unless the ordinary Jacobian vanishes. -/
noncomputable section
open Module CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.LogForm RPH.Projection RPH.Laurent RPH.Series RPH.DivisorOrder IsLocalRing
open scoped Classical

namespace RPH.LogForm

theorem vanishing_in_stalk {C B Ω : Type} [CommRing C] [CommRing B] [IsLocalRing B]
    [Field Ω] [Algebra C Ω] [IsFractionRing C Ω]
    (φ : C →+* B) (γ : B →+* Ω) (hφ : ∀ x, γ (φ x) = algebraMap C Ω x)
    {r : Ideal C} (hf : ∀ z, LocalFraction r (γ z)) {δ : C} (hδ : δ ∈ r) :
    φ δ ∈ maximalIdeal B := by
  by_contra hu
  obtain ⟨z,hz⟩ := (notMem_maximalIdeal.mp hu).exists_left_inv
  obtain ⟨a,ha,b,hb⟩ := hf z
  have eq : a = b * δ := by
    apply IsFractionRing.injective C Ω
    rw [map_mul,← hb,← hφ δ,mul_assoc,← map_mul,hz,map_one,mul_one]
  exact ha (eq ▸ r.mul_mem_left b hδ)

end RPH.LogForm

namespace RPH.ModelHeight.OverBase
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Base.ring Base.alg Base.ft Base.dom Base.integral Base.op Base.proper Base.sm
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral Cover.op Cover.proper Cover.sm
variable {K E Ω I : Type} [Field K] [Field E] [Field Ω] {ρ : K →+* E} {x : I → E}
    {B : Base ρ x} [NumberField K] {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K}
    {P : Split (f.W c) p l} [Algebra (RingOf E f.s l) Ω] {η : Ω} {V : Cover f P ρ η}
    {σ : V.X.functionField ≃+* Ω} {β : B.X.functionField ≃+* E} {τ : OverBase V B}
    [Algebra K E] [Algebra K Ω] [Algebra E Ω] {n : ℕ}
    {g : V.X ⟶ ChartTarget.space B.X f.s l} {u : Fin n → E} {v : B.X → Fin n → E}
    {L : ∀ y, LocalData V y} {y : V.X}

variable [IsScalarTower K E Ω] [IsScalarTower E (RingOf E f.s l) Ω]
    [Algebra (TorusField E f.s l) Ω] [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω]

set_option maxHeartbeats 1200000 in
theorem JacobianDecomposition.horizontal_simple (H : τ.JacobianDecomposition σ β g u v L)
    (he : (L y).embed = fromStalk σ y) (setup : Setup)
    (G : RingOf E f.s l) (hG : Squarefree G)
    (hη : η = (algebraMap (RingOf E f.s l) Ω G)⁻¹)
    (hsurj : Function.Surjective (algebraMap (TorusField E f.s l) Ω))
    {C W : Type} [CommRing C] [Algebra C Ω] [IsDomain C]
    [IsNoetherianRing C] [IsIntegrallyClosed C] [IsFractionRing C Ω]
    {r : Ideal C} [r.IsPrime] (h1 : r.height = 1) (_hu : ¬LocalFraction r η)
    {e : C} (hs : SameEquation L (algebraMap C Ω e) r y)
    {D : C} (hD : BoundaryEquation L D y) (hd : D ∉ r)
    {A : W → C} (hA : Denominators Ω E A) (ha : ∀ b, A b ∉ r)
    (δ : C) (hδ : δ ∈ r) : LocalFraction r (η * algebraMap C Ω δ) ∨ e ∈ r := by
  apply or_iff_not_imp_left.mpr
  intro hbad
  have had : (L y).Adapted := by
    let B := L y
    let _ := B.ka
    let _ := B.oa
    have := B.tower
    have := B.frac
    have := stalk_dvr L h1 hs
    have hd' := off_boundary L hs hD hd
    choose t ht using fun j => unit_off_boundary B.d hd' (B.t j)
    choose z hz using fun j => (show ∃ u, B.embed u = affineIn E Ω (l := l) f.s j from
      regular_off_boundary B.d hd' (B.zero j))
    have ht' : torusIn E Ω l = fun i => B.embed (t i) := funext ht
    have hz' : affineIn E Ω f.s = B.embed ∘ z := (funext hz).symm
    have hE := parameter_regular L hs hA ha
    obtain ⟨φ,_,hφ,_,hf,_⟩ := hs
    have hm := vanishing_in_stalk φ _ hφ hf hδ
    have hbad' : (algebraMap (RingOf E f.s l) Ω G)⁻¹ * algebraMap (O y) Ω (φ δ) ∉
        (algebraMap (O y) Ω).range := by
      rintro ⟨w,hw⟩
      apply hbad
      have eq : (L y).embed w = η * algebraMap C Ω δ :=
        hw.trans (congrArg₂ (· * ·) hη.symm (hφ δ))
      exact (congrArg (LocalFraction r) eq).mp (hf w)
    exact ⟨t,z,ht',hz',squarefree_parameters G hG hsurj _ hm hbad' hE
      B.b B.x t z B.base B.independent B.pullback ht' hz'⟩
  have hy : y ∉ V.D.support := by
    apply ((setup.line V.X).ideal V.D).1 y |>.mpr
    rw [(L y).boundary,Ideal.span_singleton_eq_top]
    exact off_boundary L hs hD hd
  obtain ⟨_,j,_,_,ho,w,hw⟩ := H.horizontal he hy (parameter_regular L hs hA ha)
    had
  obtain ⟨φ,t,hφ,hp,_,ht⟩ := hs
  let _ := (L y).oa
  have := (L y).frac
  have hi : Function.Injective (L y).embed := IsFractionRing.injective _ _
  have eq : φ e = j * w * t := hi (by rw [hφ,ht,hw,map_mul,map_mul])
  apply hp
  rw [eq]
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ ho.vanishes)

end RPH.ModelHeight.OverBase
