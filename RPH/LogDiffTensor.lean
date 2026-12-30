module

public import RPH.ModelHeightExactPair

@[expose] public section


/-! Comparing two twists of one line. The scalar at the generic point is
fixed before choosing the local equations and the local frames. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.Projection RPH.Laurent RPH.Series RPH.ModelHeight.Fibre RPH.LogForm
open scoped Classical nonZeroDivisors
namespace RPH.ModelHeight.Cover
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    {σ : V.X.functionField ≃+* Ω} {H C B : V.X.Modules} {D : V.X.IdealSheafData}

theorem RationalFrame.generic_ne (T : RationalFrame (V := V) (H := C))
    (d : Metric V.π C) (setup : Setup) : T.generic d ≠ 0 :=
  ((setup.fibre d.b V.fieldPoint).unit T.t T.mem (T.gen _ _)).ne_zero

theorem local_frame_at (V : Cover f P ρ η) (setup : Setup) {C : V.X.Modules}
    (hc : IsLine C) (y : V.X) :
    ∃ T : RationalFrame (V := V) (H := C), y ∈ T.U := by
  obtain ⟨W,hw,s,hs⟩ := (setup.line V.X).frame C hc y
  have : Nonempty W := ⟨⟨y,hw⟩⟩
  exact ⟨⟨W,field_mem W,s,hs⟩,hw⟩

set_option maxHeartbeats 1200000 in
theorem tensor_frame_scalar (setup : Setup) (hσ : Compatible V σ)
    (c₀ : Metric V.π C) (d : Metric V.π H)
    (hc : IsLine C) (hh : IsLine H) (hB : LineOf D B) (e : H ≅ tensor C B) :
    ∃ γ : Ω, γ ≠ 0 ∧ ∀ (y : V.X)
      (T : RationalFrame (V := V) (H := C)) (U : RationalFrame (V := V) (H := H)),
      y ∈ T.U → y ∈ U.U → ∀ δ : O y, idealAt D y = Ideal.span {δ} →
      Related (fromStalk σ y) (T.generic c₀) (γ * U.generic d * fromStalk σ y δ) := by
  obtain ⟨_,s,hs⟩ := hB
  choose ψ hp hn using hs
  have ht : Nonempty (⊤ : V.X.Opens) := ⟨⟨supp V.fieldPoint,trivial⟩⟩
  let β := OAI.NumberTheory.Vojta.value ψ s V.fieldPoint trivial
  have hβ : β ≠ 0 := (map_ne_zero_iff _ (eval_bijective hσ).injective).mpr
    (nonZeroDivisors.ne_zero (hn _))
  let φ := (c₀.b (supp V.fieldPoint)).toLinearMap
  let F := tensorFunctional e (evalAt V.fieldPoint) φ (ψ _).toLinearMap
  obtain ⟨κ,hκ⟩ := eval_scalar F d.b
  have hlocal (y : V.X)
      (T : RationalFrame (V := V) (H := C)) (U : RationalFrame (V := V) (H := H))
      (hy : y ∈ T.U) (hu : y ∈ U.U) (δ : O y) (hδ : idealAt D y = Ideal.span {δ}) :
      Related (fromStalk σ y) (T.generic c₀) (κ / β * U.generic d * fromStalk σ y δ) := by
    obtain ⟨W,hi,hw,t,he⟩ := B.presheaf.exists_le_germ_eq ((ψ y).symm 1) hy
    change germ B t y hw = (ψ y).symm 1 at he
    have : Nonempty W := ⟨⟨y,hw⟩⟩
    have : Nonempty U.U := ⟨⟨y,hu⟩⟩
    have gt : Generates B t y hw := (generate_test ψ t hw).mpr
      (by rw [he,LinearEquiv.apply_symm_apply]; exact isUnit_one)
    obtain ⟨z,hz,hv⟩ := section_at hσ ψ y t s hw trivial gt
    have he' : ψ y (germ B s y trivial) = z := by
      rw [hz,map_smul,he,LinearEquiv.apply_symm_apply,smul_eq_mul,mul_one]
    have hi' : Ideal.span {δ} = Ideal.span {z} := by rw [← hδ,hp,he']
    obtain ⟨u,hu'⟩ := Ideal.span_singleton_eq_span_singleton.mp hi'
    let i : W ⟶ T.U := homOfLE hi
    let v := C.presheaf.map i.op T.t
    have gv : Generates C v y hw := by
      rw [Generates,show germ C v y hw = germ C T.t y hy from
        C.presheaf.germ_res_apply i y hw T.t]
      exact T.gen _ _
    have ev : evalAt V.fieldPoint (φ (germ C v _ (field_mem W))) = T.generic c₀ :=
      congrArg (fun w => evalAt V.fieldPoint (φ w))
        (C.presheaf.germ_res_apply i _ (field_mem W) T.t)
    let r := tensorLocal e v t
    have gr : Generates H r y hw := tensor_generator e d.b c₀.b ψ gv gt
    have hr := tensor_local_eval e (evalAt V.fieldPoint) φ (ψ _).toLinearMap (field_mem W) v t
    have eq : κ * OAI.NumberTheory.Vojta.value d.b r V.fieldPoint (field_mem W) =
        T.generic c₀ * OAI.NumberTheory.Vojta.value ψ t V.fieldPoint (field_mem W) :=
      (hκ W (field_mem W) r).symm.trans (hr.trans (congrArg₂ (· * ·) ev rfl))
    obtain ⟨z',hz',hv'⟩ := section_at hσ d.b y U.t r hu hw (U.gen _ _)
    have g' := (generate_test d.b r hw).mp gr
    rw [hz',map_smul,smul_eq_mul] at g'
    obtain ⟨u',rfl⟩ := isUnit_of_mul_isUnit_left g'
    have heq : β * T.generic c₀ =
        κ * U.generic d * fromStalk σ y δ * fromStalk σ y ↑(u*u') := by
      change OAI.NumberTheory.Vojta.value ψ s V.fieldPoint trivial * _ = _
      rw [hv,← hu',show _ * _ * T.generic c₀ = fromStalk σ y (δ * ↑u) *
        (T.generic c₀ * OAI.NumberTheory.Vojta.value ψ t V.fieldPoint (field_mem W))
          from mul_right_comm _ _ _ |>.trans (mul_assoc _ _ _),
        ← eq,hv',Units.val_mul,map_mul,map_mul,RationalFrame.generic]
      ring
    refine ⟨u*u',?_⟩
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,eq_div_iff hβ,mul_comm]
    exact heq
  refine ⟨κ / β,?_,hlocal⟩
  let y := supp V.fieldPoint
  obtain ⟨T,hT⟩ := local_frame_at V setup hc y
  obtain ⟨U,hU⟩ := local_frame_at V setup hh y
  obtain ⟨u,hu⟩ := hlocal y T U hT hU _ (hp y)
  intro hz
  apply T.generic_ne c₀ setup
  rw [hu,hz,zero_mul,zero_mul,zero_mul]

end RPH.ModelHeight.Cover
