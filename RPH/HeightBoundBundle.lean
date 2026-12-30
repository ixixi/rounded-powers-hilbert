module

public import RPH.HeightBoundSegre
public import RPH.ModelCommonBig
public import RPH.ModelHeightExact

@[expose] public section


/-! Construct the big line with its height formula, using the very
same integral generators for the metric and the section ratios. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open Height RPH.Projection RPH.Laurent RPH.Series
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper Family.ft

variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω}

namespace Cover
variable (V : Cover f P ρ η) (M : Arithmetic V.π) (F : Family (V.i ≫ M.j) V.ι)
    (setup : Setup)

include setup in
set_option maxHeartbeats 1800000 in
theorem normalize_with_height {J : Type} [Fintype J] (u : J → V.R)
    (hw : HeightBound.Full V.ι u Finset.univ F.w) :
    ∃ (H : V.X.Modules) (_ : IsLine H) (d : Metric V.π H),
      Nonempty (H ≅ pb M.j F.H) ∧ IntegralGenerators V.i V.hi V.ι d (RingHom.id Ω) ∧
      (∀ y : V.R →ₐ[K] K, Module.finrank ℚ K * d.height (chartPoint V.i V.hi y) =
        ∑ j, logHeight₁ (y (u j))) ∧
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
  refine ⟨_,hH,d,⟨Iso.refl _⟩,⟨F.I,F.ft,F.s,g,1,zero_lt_one,F.gen,hlow,fun _ => ⟨_,rfl⟩,
    ⟨F.k,hg⟩,fun y => hv K y⟩,?_,
    t,((setup.fibre d.b V.fieldPoint).unit t trivial (ht _)).ne_zero,
    fun i => ⟨restrictSection d.m (F.s i),he i⟩⟩
  intro y
  obtain ⟨a,ha,hy⟩ := hv K y
  have hval : d₀.sections (chartPoint V.i V.hi y) F.s = a • (fun i => y (g i)) := funext hy
  have hgg (i) : V.ι (g i) = F.w i := (hu i).symm.trans (he i)
  refine (d₀.normalized_height (chartPoint V.i V.hi y) setup hH F.s F.gen).trans ?_
  rw [hval, logHeight_smul_eq_logHeight _ ha]
  exact hw.height V.inj hgg y.toRingHom

end Cover


section
variable {J : Type} [Fintype J] {T : Scheme.{0}} (V : Cover f P ρ η)
local notation "U" => (∏ᶜ lines J)
local notation "π₀" => Pi.π (lines J)

set_option maxHeartbeats 1800000 in
theorem pulled_coordinates_height (setup : Setup) (A : Pencil)
    (g : V.X ⟶ T) (q : J → (T ⟶ ProjectiveLine.line)) (u : J → V.R)
    (h : ∀ j, V.i ≫ g ≫ q j = atValue (u j) ≫ ProjectiveLine.chart) :
    ∃ (L : (U).Modules) (H : V.X.Modules) (_ : IsLine H) (d : Metric V.π H),
      ProductLine A π₀ Finset.univ L ∧ IsLine L ∧
      Nonempty (H ≅ pb g (pb (Pi.lift (f := lines J) q) L)) ∧
      IntegralGenerators V.i V.hi V.ι d (RingHom.id Ω) ∧
      (∀ y : V.R →ₐ[K] K, Module.finrank ℚ K * d.height (chartPoint V.i V.hi y) =
        ∑ j, logHeight₁ (y (u j))) ∧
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
  obtain ⟨F,hF,hg⟩ := HeightBound.product A setup _ V.ι u π₀ he Finset.univ
  obtain ⟨H,hH,d,⟨e⟩,hi,hheight,t,ht,hs⟩ :=
    V.normalize_with_height M (Family.inverse setup a F) setup u hg
  refine ⟨F.H,H,hH,d,hF,F.line,⟨?_⟩,hi,hheight,t,ht,?_⟩
  · refine e ≪≫ (Scheme.Modules.pullbackComp M.j a).app F.H ≪≫ ?_
    rw [comm]
    exact ((Scheme.Modules.pullbackComp g b).app F.H).symm
  intro j
  obtain ⟨k,hk⟩ := hg.coord j
  rw [← hk]
  exact hs k

end

attribute [local instance] Base.ring Base.alg Base.ft Base.dom Base.integral Base.op
variable {I : Type} {x : I → E}
    {V : Cover f P ρ η} {B : Base ρ x} (τ : OverBase V B)
local notation "T" => ChartTarget.space B.X f.s l
local notation "J" => I ⊕ Fin f.s ⊕ Fin l
local notation "π₀" => ChartTarget.coord B.X f.s l

namespace OverBase

variable [Algebra (TorusField E f.s l) Ω]
    [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω]

variable [Fintype I]

set_option maxHeartbeats 1350000 in
theorem target_bundle_height (setup : Setup) (A : Pencil) {n : ℕ} (u : Fin n → E)
    (hu : let _ := ρ.toAlgebra; IsTranscendenceBasis K u)
    (hj : ∀ i, u i ∈ Set.range x)
    (g : V.X ⟶ T) (hb : g ≫ prod.fst = τ.proj)
    (ht : ∀ i, g ≫ π₀ (.inl i) = V.q (.inl (i,true)))
    (hz : ∀ j, V.i ≫ g ≫ π₀ (.inr j) =
      atValue (affineValue V none j) ≫ ProjectiveLine.chart) :
    ∃ (L : (∏ᶜ lines (J)).Modules) (H : V.X.Modules) (_ : IsLine H) (d : Metric V.π H),
      ProductLine A (Pi.π (lines (J))) Finset.univ L ∧ IsLine L ∧
      Nonempty (H ≅ pb g (pb (Pi.lift (f := lines (J)) (target B f.s l)) L)) ∧
      Big V.π H ∧ IntegralGenerators V.i V.hi V.ι d (RingHom.id Ω) ∧
      ∀ y : V.R →ₐ[K] K, Module.finrank ℚ K * d.height (chartPoint V.i V.hi y) =
        ∑ j, logHeight₁ (y (τ.functions j)) := by
  obtain ⟨L,H,hh,d,hL,hl,he,hi,hheight,t,h₀,hs⟩ :=
    pulled_coordinates_height V setup A g (target B f.s l) τ.functions (τ.target_eq g hb ht hz)
  exact ⟨L,H,hh,d,hL,hl,he,τ.target_big setup u hu hj hh d.b t h₀ hs,hi,hheight⟩

end OverBase
end RPH.ModelHeight
