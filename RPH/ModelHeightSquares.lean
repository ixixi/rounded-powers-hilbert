module

public import RPH.ModelHeightJ
public import RPH.LogRational

@[expose] public section


/-! The first auxiliary line uses all choices of denominator coordinates
with exponent zero or two. The section with all exponents zero is divisible
locally by the product of the squared infinity equations. -/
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

theorem clear_square (p w : Fin n → Ω) (hp : ∀ i, p i = 1 ∨ p i * w i = 1) :
    ∃ d : Fin n →₀ ℕ, (∀ i, d i ≤ 2) ∧ (∏ i, p i ^ 2) * (∏ i, w i ^ d i) = 1 := by
  let d := Finsupp.equivFunOnFinite.symm (fun i => if p i = 1 then 0 else 2)
  have he (i) : d i = if p i = 1 then 0 else 2 := by simp [d]
  refine ⟨d,fun i => by rw [he]; split <;> decide,?_⟩
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [he]
  split
  · rename_i hi
    rw [hi,one_pow,pow_zero,one_mul]
  · rename_i hi
    rw [← mul_pow,(hp i).resolve_left hi,one_pow]

variable {B : V.X.Modules} (b : Metric V.π B)

theorem global_ratio (hσ : Compatible V σ) (setup : Setup) (s : Γ(B,⊤))
    (y : V.X) (W : RationalFrame (V := V) (H := B)) (hw : y ∈ W.U) :
    ∃ a : O y, valOf b.b s V.fieldPoint trivial / W.generic b = fromStalk σ y a := by
  have : Nonempty W.U := ⟨⟨y,hw⟩⟩
  obtain ⟨r,hr⟩ := regular_ratio b.b W.t W.gen s
  have hn : W.generic b ≠ 0 := ((setup.fibre b.b V.fieldPoint).unit W.t W.mem (W.gen _ _)).ne_zero
  refine ⟨V.X.presheaf.germ W.U y hw r,?_⟩
  have hv : inField σ W.U r = scalar (evalAt V.fieldPoint) W.U W.mem r := hσ W.U W.mem r
  rw [fromStalk_germ,div_eq_iff hn,hv]
  change evalAt V.fieldPoint (b.b _ (germ B s _ trivial)) = _
  rw [← hr _ W.mem,map_smul,smul_eq_mul,map_mul]
  rfl

variable (M : Arithmetic V.π) (G : Family (V.i ≫ M.j) V.ι)
    (e : Metric V.π (pb M.j G.H))

theorem family_ratios (hσ : Compatible V σ) (setup : Setup) :
    ∃ S : RationalFrame (V := V) (H := pb M.j G.H),
      ∀ i, valOf e.b (V.fromFamily M G i) V.fieldPoint trivial = G.w i * S.generic e := by
  let B := pb M.j G.H
  let s := V.fromFamily M G
  have ht : Generates B (s G.k) (supp V.fieldPoint) trivial :=
    pull_generator (Iso.refl B) (G.s G.k) _ trivial (G.frame _)
  have hk := ((setup.fibre e.b V.fieldPoint).unit _ _ ht).ne_zero
  obtain ⟨S,hs⟩ := frame_of_value e hσ setup ((setup.line _).pull _ _ G.line) hk
  refine ⟨S,fun j => ?_⟩
  have hr : Ratio (V.fieldPoint ≫ M.j) (G.s G.k) (G.s j) (G.w j) := by
    rw [fieldPoint,Category.assoc]
    exact G.ratio j
  rw [hs]
  exact (div_eq_iff hk).mp ((hr.inverse (Iso.refl B)).value ht setup e.b)

end RPH.ModelHeight.Cover
