module

public import RPH.ModelHeightReach

@[expose] public section


/-! The same local product of rational sections gives the integral
equation off the boundary and controls each translated chart. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.ModelHeight.Fibre RPH.Projection RPH.Laurent RPH.LogForm
open RPH.DivisorOrder RPH.Series
open scoped Classical
namespace RPH.ModelHeight.Cover
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper Family.ft
variable {K E Ω α : Type} [Field K] [NumberField K] [Field E] [Field Ω] [Fintype α]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    [Algebra K E] [Algebra E Ω] [Algebra K Ω]
    {M : Arithmetic V.π} {F : Family (V.i ≫ M.j) V.ι}
    (L : ∀ y, LocalData V y) (σ : V.X.functionField ≃+* Ω)

attribute [local instance] PoleChart.inhabited

variable {n : ℕ} {e : E} (D : V.Correction M F n e) (m : ℕ)

variable {L σ D m} (A : CorrectedChart L σ D m)
local notation "valOf" => OAI.NumberTheory.Vojta.value

variable {H B : V.X.Modules} (d : Metric V.π H) (b : Metric V.π B)
    (R : RationalFrame (V := V) (H := H)) (S : RationalFrame (V := V) (H := B))

def RealizesJ (L : ∀ y, LocalData V y) : Prop :=
  ∀ (y : V.X) (U : RationalFrame (V := V) (H := H)) (W : RationalFrame (V := V) (H := B)),
    y ∈ U.U → y ∈ W.U →
    ∃ a : O y, R.ratio U d * S.ratio W b = (L y).j * (L y).embed a

theorem infinity_units (setup : Setup) {y : V.X} (hy : y ∉ V.D.support)
    (A : LocalData V y) : IsUnit (∏ i, A.h₀ i) := by
  let _ := A.oa
  have hd := ((setup.line V.X).ideal V.D).1 y |>.mp hy
  rw [A.boundary,Ideal.span_singleton_eq_top] at hd
  apply IsUnit.prod_iff.mpr
  intro i _
  rcases A.zero i with ⟨h,_⟩|⟨_,h⟩
  · rw [h]
    exact isUnit_one
  exact IsLocalRing.notMem_maximalIdeal.mp (mt (h _ inferInstance)
    (IsLocalRing.notMem_maximalIdeal.mpr hd))

theorem RealizesJ.regular (h : RealizesJ d b R S L) (setup : Setup) :
    RegularPair d b R S L := by
  intro y hy U W hu hw
  obtain ⟨r,hr⟩ := h y U W hu hw
  obtain ⟨u,he⟩ := infinity_units setup hy (L y)
  refine ⟨↑(u⁻¹) * r,?_⟩
  rw [hr,LocalData.zeroEquation,← he,mul_assoc,← map_mul,← mul_assoc,Units.mul_inv,one_mul]

theorem infinity_cancel (y : V.X) (A : LocalData V y) (v : RPH.Place K) :
    ∃ I : Finset (Fin l), A.embed (∏ i, A.h v i) *
      V.ι (∏ i ∈ I, translated f P V.u V.tor v i) = 1 := by
  let _ := A.oa
  have := A.frac
  let Q := fun i => A.embed (A.h v i) ≠ 1
  refine ⟨Finset.univ.filter Q,?_⟩
  rw [map_prod,map_prod,Finset.prod_filter,← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  by_cases hi : Q i
  · rw [ite_eq_left hi]
    rcases infinity_chart A.prime (A.affine v i) with ⟨ha,_⟩|⟨ha,_⟩
    · exact (hi ha).elim
    exact ha
  · rw [ite_eq_right hi,mul_one]
    exact not_not.mp hi

theorem RealizesJ.factor (h : RealizesJ d b R S L)
    (hc : ∀ y, (L y).embed = fromStalk σ y) (y : V.X)
    (U : RationalFrame (V := V) (H := H)) (W : RationalFrame (V := V) (H := B))
    (hu : y ∈ U.U) (hw : y ∈ W.U) (v : RPH.Place K) :
    ∃ (T : V.X.Opens) (_ : y ∈ T) (_ : Nonempty T) (z : Γ(V.X,T)) (I : Finset (Fin l)),
      R.ratio U d * S.ratio W b = inField σ T z *
        V.ι (∏ i ∈ I, translated f P V.u V.tor v i) := by
  obtain ⟨a,ha⟩ := h y U W hu hw
  obtain ⟨I,hi⟩ := infinity_cancel y (L y) v
  obtain ⟨T,ht,z,hz⟩ := V.X.presheaf.exists_germ_eq (a * coefficient L v y)
  have : Nonempty T := ⟨⟨y,ht⟩⟩
  refine ⟨T,ht,this,z,I,?_⟩
  rw [ha,← fromStalk_germ σ ht,hz,← hc,map_mul,coefficient_eq,
    mul_assoc,mul_assoc,hi,mul_one,mul_comm]

end RPH.ModelHeight.Cover
