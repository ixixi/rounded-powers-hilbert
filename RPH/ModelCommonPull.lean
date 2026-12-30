module

public import RPH.ModelCommonSegre
public import RPH.BaseModel

@[expose] public section

/-! Retain the line on the arithmetic model through normalization
and identify the resulting line with the pullback of a Segre product. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Projection RPH.Laurent RPH.Series
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper Family.ft

variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω}
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))

namespace Cover
variable (V : Cover f P ρ η) (M : Arithmetic V.π) (F : Family (V.i ≫ M.j) V.ι)
    (setup : Setup)

include setup in
set_option maxHeartbeats 1000000 in
theorem normalize_source {T : Type} [Field T] (κ : T →+* Ω)
    (hw : ∀ i, ∃ z, κ z = F.w i) :
    ∃ (H : V.X.Modules) (_ : IsLine H) (d : Metric V.π H),
      Nonempty (H ≅ pb M.j F.H) ∧ IntegralGenerators V.i V.hi V.ι d κ ∧
      ∃ t : Γ(H,⊤), OAI.NumberTheory.Vojta.value d.b t V.fieldPoint trivial ≠ 0 ∧
        ∀ i, ∃ s : Γ(H,⊤), OAI.NumberTheory.Vojta.value d.b s V.fieldPoint trivial /
          OAI.NumberTheory.Vojta.value d.b t V.fieldPoint trivial = F.w i := by
  have hH := (setup.line _).pull M.j F.H F.line
  obtain ⟨b⟩ := (setup.line _).coords _ hH
  obtain ⟨m⟩ := ((setup.arithmetic V.π).weil _ hH).hermitian b
  let d₀ : Metric V.π (pb M.j F.H) := ⟨M.model F.H F.line,b,m⟩
  have : Nonempty F.I := ⟨F.k⟩
  let hgen := d₀.generic_generation F.s F.gen
  let d := d₀.normalized F.s setup hgen (d₀.regular_ratios F.s)
  have hlow : d.lower F.s 1 := d₀.normalized_lower F.s setup hgen (d₀.regular_ratios F.s)
  let t := restrictSection d.m (F.s F.k)
  have ht (x) : Generates _ t (V.i x) trivial :=
    pull_generator d.m.ident (F.s F.k) (V.i x) trivial (F.frame x)
  have he (i) : OAI.NumberTheory.Vojta.value d.b (restrictSection d.m (F.s i)) V.fieldPoint trivial /
      OAI.NumberTheory.Vojta.value d.b t V.fieldPoint trivial = F.w i := by
    have hr : Ratio (V.fieldPoint ≫ M.j) (F.s F.k) (F.s i) (F.w i) := by
      rw [fieldPoint,Category.assoc]
      exact F.ratio i
    exact (hr.inverse d.m.ident).value (ht _) setup d.b
  obtain ⟨g,hg,hu,hv⟩ := V.integral_of_frame setup d F.s F.k ht
  refine ⟨_,hH,d,⟨Iso.refl _⟩,⟨F.I,F.ft,F.s,g,1,zero_lt_one,F.gen,hlow,?_,⟨F.k,hg⟩,fun y => hv K y⟩,
    t,((setup.fibre d.b V.fieldPoint).unit t trivial (ht _)).ne_zero,
    fun i => ⟨restrictSection d.m (F.s i),he i⟩⟩
  intro i
  obtain ⟨z,hz⟩ := hw i
  exact ⟨z,hz.trans ((he i).symm.trans (hu i))⟩

end Cover

abbrev lines (J : Type) : J → Scheme.{0} := fun _ => ProjectiveLine.line

section
variable {J : Type} [Fintype J] {T : Scheme.{0}} (V : Cover f P ρ η)
local notation "U" => (∏ᶜ lines J)
local notation "π₀" => Pi.π (lines J)

set_option maxHeartbeats 1100000 in
theorem pulled_coordinates (setup : Setup) (A : Pencil)
    (g : V.X ⟶ T) (q : J → (T ⟶ ProjectiveLine.line)) (u : J → V.R)
    (h : ∀ j, V.i ≫ g ≫ q j = atValue (u j) ≫ ProjectiveLine.chart) :
    ∃ (L : (U).Modules) (H : V.X.Modules) (_ : IsLine H) (d : Metric V.π H),
      ProductLine A π₀ Finset.univ L ∧ IsLine L ∧
      Nonempty (H ≅ pb g (pb (Pi.lift (f := lines J) q) L)) ∧
      IntegralGenerators V.i V.hi V.ι d (RingHom.id Ω) ∧
      ∃ t : Γ(H,⊤), OAI.NumberTheory.Vojta.value d.b t V.fieldPoint trivial ≠ 0 ∧
        ∀ j, ∃ s : Γ(H,⊤), OAI.NumberTheory.Vojta.value d.b s V.fieldPoint trivial /
          OAI.NumberTheory.Vojta.value d.b t V.fieldPoint trivial = V.ι (u j) := by
  obtain ⟨M,r,hr⟩ := arithmetic V.π setup A (fun j => g ≫ q j)
  let a := Pi.lift (f := lines J) r
  let b := Pi.lift (f := lines J) q
  have comm : M.j ≫ a = g ≫ b := by
    apply Pi.hom_ext
    intro j
    unfold a b
    rw [Category.assoc,Category.assoc,Pi.lift_comp_π,Pi.lift_comp_π,hr]
  have he (j : J) : ((V.i ≫ M.j) ≫ a) ≫ π₀ j = atValue (u j) ≫ ProjectiveLine.chart := by
    rw [Category.assoc V.i,comm,Category.assoc,Category.assoc]
    unfold b
    rw [Pi.lift_comp_π,h]
  obtain ⟨F,hF,hg⟩ := product_family A setup _ V.ι u π₀ he Finset.univ
  obtain ⟨H,hH,d,⟨e⟩,hi,t,ht,hs⟩ :=
    V.normalize_source M (Family.inverse setup a F) setup (RingHom.id Ω) (fun i => ⟨_,rfl⟩)
  refine ⟨F.H,H,hH,d,hF,F.line,⟨?_⟩,hi,t,ht,?_⟩
  · refine e ≪≫ (Scheme.Modules.pullbackComp M.j a).app F.H ≪≫ ?_
    rw [comm]
    exact ((Scheme.Modules.pullbackComp g b).app F.H).symm
  intro j
  obtain ⟨k,hk⟩ := hg j (Finset.mem_univ _)
  rw [← hk]
  exact hs k

end
end RPH.ModelHeight
