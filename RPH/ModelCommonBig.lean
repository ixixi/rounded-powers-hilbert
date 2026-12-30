module

public import RPH.ModelCommonPull
public import RPH.HeightBigCoordinates
public import RPH.HeightBigTotal

@[expose] public section

/-! Use only the coordinates of the fixed parameter model, the torus
and the affine factor to produce the big line. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.LogForm RPH.Projection RPH.Laurent RPH.Series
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

attribute [local instance] Base.ring Base.alg Base.ft Base.dom Base.integral Base.op
variable {I : Type} {x : I → E}
    {V : Cover f P ρ η} {B : Base ρ x} (τ : OverBase V B)
local notation "T" => ChartTarget.space B.X f.s l
local notation "J" => I ⊕ Fin f.s ⊕ Fin l
local notation "π₀" => ChartTarget.coord B.X f.s l

namespace OverBase

def functions : J → V.R :=
  Sum.elim (fun j => τ.map (B.u j))
    (Sum.elim (fun i => V.u (.inl (i,true))) (fun i => V.u (.inr i)))

def target (B : Base ρ x) (s l : ℕ) :
    I ⊕ Fin s ⊕ Fin l → (ChartTarget.space B.X s l ⟶ ProjectiveLine.line) :=
  Sum.elim (fun j => prod.fst ≫ B.q j) (ChartTarget.coord B.X s l)

theorem target_eq (g : V.X ⟶ T) (hb : g ≫ prod.fst = τ.proj)
    (ht : ∀ i, g ≫ π₀ (.inl i) = V.q (.inl (i,true)))
    (hz : ∀ j, V.i ≫ g ≫ π₀ (.inr j) =
      atValue (affineValue V none j) ≫ ProjectiveLine.chart)
    (j : J) :
    V.i ≫ g ≫ target B f.s l j = atValue (τ.functions j) ≫ ProjectiveLine.chart := by
  rcases j with j | j | j
  · simp only [target,functions,Sum.elim_inl,← Category.assoc g,hb]
    exact (τ.coordinate j).2
  · simp only [target,functions,Sum.elim_inr,Sum.elim_inl,ht]
    exact V.hq _
  exact hz j

variable [Algebra (TorusField E f.s l) Ω]
    [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω]

set_option maxHeartbeats 1200000 in
theorem target_big (setup : Setup) {n : ℕ} (u : Fin n → E)
    (hu : let _ := ρ.toAlgebra; IsTranscendenceBasis K u)
    (hj : ∀ i, u i ∈ Set.range x) {H : V.X.Modules} (hh : IsLine H)
    (b : StalkCoordinates H) (t : Γ(H,⊤))
    (ht : OAI.NumberTheory.Vojta.value b t V.fieldPoint trivial ≠ 0)
    (hs : ∀ j, ∃ s : Γ(H,⊤), OAI.NumberTheory.Vojta.value b s V.fieldPoint trivial /
      OAI.NumberTheory.Vojta.value b t V.fieldPoint trivial = V.ι (τ.functions j)) : Big V.π H := by
  let _ := ρ.toAlgebra
  let _ := (κ₀).toAlgebra
  let _ := ((κ₀).comp ρ).toAlgebra
  have : IsScalarTower K E Ω := .of_algebraMap_eq' rfl
  have : IsScalarTower E (RingOf E f.s l) Ω := .of_algebraMap_eq' rfl
  let w : Fin n ⊕ Fin f.s ⊕ Fin l → Ω :=
    Sum.elim (κ₀ ∘ u) (Sum.elim (torusIn E Ω l) (affineIn E Ω f.s))
  have hw : IsTranscendenceBasis K w := laurent_basis (s := f.s) (l := l) hu
  have sec (i) : ∃ s : Γ(H,⊤), OAI.NumberTheory.Vojta.value b s V.fieldPoint trivial /
      OAI.NumberTheory.Vojta.value b t V.fieldPoint trivial = w i := by
    rcases i with i | i | i
    · obtain ⟨j,hj⟩ := hj i
      simp only [w,Sum.elim_inl,Function.comp_apply]
      rw [← hj,← (τ.coordinate j).1]
      exact hs (.inl j)
    · obtain ⟨s,he⟩ := hs (.inr (.inl i))
      exact ⟨s,he.trans (V.hu _)⟩
    obtain ⟨s,he⟩ := hs (.inr (.inr i))
    exact ⟨s,he.trans (V.hu _)⟩
  choose s h using sec
  have hy : V.fieldPoint ≫ V.π = spMap (algebraMap K Ω) := by
    rw [Cover.fieldPoint, Category.assoc, V.hi, spMap, spMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show V.ι.comp (algebraMap K V.R) = algebraMap K Ω from RingHom.ext V.hc]
  have hd : Algebra.trdeg K Ω ≤ Fintype.card (Fin n ⊕ Fin f.s ⊕ Fin l) := by
    rw [← hw.cardinalMk_eq_trdeg,Cardinal.mk_fintype]
  apply big_of_total_ratios setup hh
    (Dimension.generic_le V.fieldPoint hy (Dimension.chart_generic V.i V.ι V.inj) hd)
    V.fieldPoint hy b t s ht
  rw [show (fun i => OAI.NumberTheory.Vojta.value b (s i) V.fieldPoint trivial /
      OAI.NumberTheory.Vojta.value b t V.fieldPoint trivial) = w from funext h]
  exact hw.1

variable [Fintype I]

set_option maxHeartbeats 1350000 in
theorem target_bundle (setup : Setup) (A : Pencil) {n : ℕ} (u : Fin n → E)
    (hu : let _ := ρ.toAlgebra; IsTranscendenceBasis K u)
    (hj : ∀ i, u i ∈ Set.range x)
    (g : V.X ⟶ T) (hb : g ≫ prod.fst = τ.proj)
    (ht : ∀ i, g ≫ π₀ (.inl i) = V.q (.inl (i,true)))
    (hz : ∀ j, V.i ≫ g ≫ π₀ (.inr j) =
      atValue (affineValue V none j) ≫ ProjectiveLine.chart) :
    ∃ (L : (∏ᶜ lines (J)).Modules) (H : V.X.Modules) (_ : IsLine H) (d : Metric V.π H),
      ProductLine A (Pi.π (lines (J))) Finset.univ L ∧ IsLine L ∧
      Nonempty (H ≅ pb g (pb (Pi.lift (f := lines (J)) (target B f.s l)) L)) ∧
      Big V.π H ∧ IntegralGenerators V.i V.hi V.ι d (RingHom.id Ω) := by
  obtain ⟨L,H,hh,d,hL,hl,he,hi,t,h₀,hs⟩ :=
    pulled_coordinates V setup A g (target B f.s l) τ.functions (τ.target_eq g hb ht hz)
  exact ⟨L,H,hh,d,hL,hl,he,τ.target_big setup u hu hj hh d.b t h₀ hs,hi⟩

end OverBase
end RPH.ModelHeight
