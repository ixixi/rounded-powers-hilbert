module

public import RPH.ModelHeightSegre

@[expose] public section


/-! When the scaled weights generate the unit ideal, the divisibility
of the rational frame by the specified equation is an equality up to a unit. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.ModelHeight.Fibre RPH.Projection RPH.Laurent RPH.LogForm
open scoped Classical
namespace RPH.ModelHeight.Cover
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper Family.ft
variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c n : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    {σ : V.X.functionField ≃+* Ω}
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))
local notation "valOf" => OAI.NumberTheory.Vojta.value

variable {B : V.X.Modules} (b : Metric V.π B)

theorem global_unit (hσ : Compatible V σ) (setup : Setup) (s : Γ(B,⊤))
    (y : V.X) (W : RationalFrame (V := V) (H := B)) (hw : y ∈ W.U)
    (hs : Generates B s y trivial) :
    ∃ a : (O y)ˣ, valOf b.b s V.fieldPoint trivial / W.generic b = fromStalk σ y a := by
  have : Nonempty W.U := ⟨⟨y,hw⟩⟩
  obtain ⟨r,hr⟩ := regular_ratio b.b W.t W.gen s
  have hn : W.generic b ≠ 0 := ((setup.fibre b.b V.fieldPoint).unit W.t W.mem (W.gen _ _)).ne_zero
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
    (show germ B W.t y hw ∈ Submodule.span (O y) {germ B s y trivial} by
      rw [hs]
      exact Submodule.mem_top)
  rw [← hr y hw,smul_smul] at hc
  have h : c * V.X.presheaf.germ W.U y hw r = 1 :=
    scalar_unique b.b W.t y hw (W.gen _ _) (hc.trans (one_smul _ _).symm)
  let a : (O y)ˣ := ⟨_,c,(mul_comm _ _).trans h,h⟩
  refine ⟨a,?_⟩
  change _ = fromStalk σ y (V.X.presheaf.germ W.U y hw r)
  have hv : inField σ W.U r = scalar (evalAt V.fieldPoint) W.U W.mem r := hσ W.U W.mem r
  rw [fromStalk_germ,div_eq_iff hn,hv]
  change evalAt V.fieldPoint (b.b _ (germ B s _ trivial)) = _
  rw [← hr _ W.mem,map_smul,smul_eq_mul,map_mul]
  rfl

variable (M : Arithmetic V.π) (G : Family (V.i ≫ M.j) V.ι)
    (e : Metric V.π (pb M.j G.H))

theorem segre_unit (hσ : Compatible V σ) (setup : Setup)
    (S : RationalFrame (V := V) (H := pb M.j G.H))
    (hs : ∀ i, valOf e.b (V.fromFamily M G i) V.fieldPoint trivial = G.w i * S.generic e)
    (y : V.X) (W : RationalFrame (V := V) (H := pb M.j G.H)) (hw : y ∈ W.U)
    (q : Ω) (hq : G.Clears (fromStalk σ y).range q) :
    Related (fromStalk σ y) (S.ratio W e) q := by
  obtain ⟨h,⟨i,hi⟩⟩ := hq
  obtain ⟨a,ha⟩ := global_ratio e hσ setup (V.fromFamily M G i) y W hw
  have he : S.ratio W e = q * fromStalk σ y a := by
    rw [RationalFrame.ratio,← ha,hs,← mul_div_assoc,← mul_assoc,hi,one_mul]
  obtain ⟨j,hj⟩ := G.gen (M.j y)
  have hg := pull_generator (Iso.refl (pb M.j G.H)) (G.s j) y trivial hj
  obtain ⟨u,hu⟩ := global_unit e hσ setup (V.fromFamily M G j) y W hw hg
  obtain ⟨r,hr⟩ := h j
  have H : r*a = ↑u := by
    let _ := (fromStalk σ y).toAlgebra
    have := fraction_stalk σ y
    apply IsFractionRing.injective (O y) Ω
    change fromStalk σ y _ = fromStalk σ y _
    rw [map_mul,hr,← hu,hs,mul_div_assoc,← RationalFrame.ratio,he]
    ring
  have ha' : IsUnit a := isUnit_of_mul_isUnit_right (show IsUnit (r*a) from H.symm ▸ u.isUnit)
  obtain ⟨v,hv⟩ := ha'
  exact ⟨v,by rwa [hv]⟩

end RPH.ModelHeight.Cover
