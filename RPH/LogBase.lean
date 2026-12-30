module

public import RPH.LogStalk
public import RPH.ModelHeightGenerated
public import RPH.ModelHeightHomogeneous

@[expose] public section


/-! Homogeneous equations for the vertical sections from a finite
family of base generators on the very same projective model. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.Box RPH.Moving RPH.Projection RPH.ModelHeight RPH.Laurent RPH.ModelHeight.Fibre
open scoped Classical
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {K E Ω α : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω}
    (V : Cover f P ρ η) [Algebra K E] [Algebra E Ω]
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))
local notation "valOf" => OAI.NumberTheory.Vojta.value

structure BaseSections (x : α → E) where
  H : V.X.Modules
  line : IsLine H
  d : Metric V.π H
  generated : IntegralGenerators V.i V.hi V.ι d κ₀
  t : Γ(H,⊤)
  s : α → Γ(H,⊤)
  ht : valOf d.b t V.fieldPoint trivial ≠ 0
  ratio : ∀ i, valOf d.b (s i) V.fieldPoint trivial / valOf d.b t V.fieldPoint trivial =
    algebraMap E Ω (x i)

variable [Fintype α] [IsScalarTower E (RingOf E f.s l) Ω] (x : α → E)

def baseValues (x : α → E) (Ω : Type) [Field Ω] [Algebra E Ω] : Finset Ω :=
  Finset.univ.image (algebraMap E Ω ∘ x)

omit [Algebra K E] in
theorem base_sections (setup : Setup) (A : Pencil) (hW : V.extendsOn (baseValues x Ω)) :
    Nonempty (BaseSections V x) := by
  have hk (w) (hw : w ∈ baseValues x Ω) : ∃ z, κ₀ z = w := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    exact ⟨x i,(IsScalarTower.algebraMap_apply E (RingOf E f.s l) Ω _).symm⟩
  obtain ⟨H,hH,d,hG,t,ht,h⟩ := V.base_model setup A _ hW hk
  choose s hs using fun i => h _ (Finset.mem_image_of_mem (algebraMap E Ω ∘ x)
    (Finset.mem_univ i))
  exact ⟨⟨H,hH,d,hG,t,s,ht,hs⟩⟩

omit [Algebra K E] [Fintype α] [IsScalarTower E (RingOf E f.s l) Ω] in
theorem base_coefficients (B : BaseSections V x) (U : V.X.Opens) (h : supp V.fieldPoint ∈ U)
    (a : Γ(B.H,U)) (ha : ∀ y hy, Generates B.H a y hy) :
    let g := scalar (evalAt V.fieldPoint) U h
    ∃ u v : α → Γ(V.X,U),
      (∀ i, g (u i) = g (v i) * algebraMap E Ω (x i)) ∧ (∀ i, g (v i) ≠ 0) := by
  let g := scalar (evalAt V.fieldPoint) U h
  let b := valOf B.d.b a V.fieldPoint h
  have coeff (s : Γ(B.H,⊤)) : ∃ z : Γ(V.X,U), valOf B.d.b s V.fieldPoint trivial = g z * b := by
    obtain ⟨r,hr⟩ := regular_ratio B.d.b a ha s
    refine ⟨r,?_⟩
    change evalAt V.fieldPoint (B.d.b _ (germ B.H s _ trivial)) = _
    rw [← hr _ h,map_smul,smul_eq_mul,map_mul]
    rfl
  obtain ⟨v,hv⟩ := coeff B.t
  choose u hu using fun i => coeff (B.s i)
  have hn := B.ht
  rw [hv] at hn
  refine ⟨u,fun _ => v,?_,fun _ => left_ne_zero_of_mul hn⟩
  intro i
  have he := (div_eq_iff B.ht).mp (B.ratio i)
  rw [hu,hv] at he
  apply mul_right_cancel₀ (right_ne_zero_of_mul hn)
  rw [he,← mul_assoc,mul_comm (algebraMap E Ω _)]

omit [IsScalarTower E (RingOf E f.s l) Ω] in
theorem equations_from_base (B : BaseSections V x)
    (hx : IntermediateField.adjoin K (Set.range x) = ⊤)
    (U : V.X.Opens) (h : supp V.fieldPoint ∈ U)
    (a : Γ(B.H,U)) (ha : ∀ y hy, Generates B.H a y hy)
    (g : K →+* Γ(V.X,U))
    (hg : ∀ c, scalar (evalAt V.fieldPoint) U h (g c) = algebraMap E Ω (algebraMap K E c)) :
    let φ := scalar (evalAt V.fieldPoint) U h
    let _ := φ.toAlgebra
    ∃ u v : α → Γ(V.X,U),
      Denominators Ω E (BaseForm.localValue (x := x) g u v) ∧
      ∀ b : BaseForm K x, φ (BaseForm.localValue g u v b) ≠ 0 := by
  let φ := scalar (evalAt V.fieldPoint) U h
  let _ := φ.toAlgebra
  obtain ⟨u,v,hu,hv⟩ := base_coefficients V x B U h a ha
  exact ⟨u,v,denominators x hx g u v hg hu,BaseForm.localValue_nonzero g u v hg hu hv⟩

end RPH.LogForm
