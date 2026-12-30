module

public import RPH.BasePullDivisor
public import RPH.BasePullLower

@[expose] public section


/-! The actual correction metrics have small heights on one common chart.
The parameter sections have the ratios of the projected coordinates. -/
noncomputable section
open Filter Topology CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta MvPolynomial
open RPH.Projection RPH.GenericLaurent RPH.Laurent RPH.Series RPH.ModelHeight.Fibre RPH.LogForm
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Base.ring Base.alg Base.ft Base.dom Base.integral Base.op Base.proper Base.sm
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral Cover.op Cover.proper Cover.sm Family.ft
variable {K E Ω I : Type} [Field K] [Field E] [Field Ω] {ρ : K →+* E} {x : I → E}
    {B : Base ρ x} {β : B.X.functionField ≃+* E}

variable [NumberField K] {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {η : Ω} {V : Cover f P ρ η}
    {σ : V.X.functionField ≃+* Ω} (τ : OverBase V B)
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))

open RPH.GenericGerms RPH.GenericIndependence RPH.Parameters

namespace Cover
variable (V : Cover f P ρ η) {H : V.X.Modules} (d : Metric V.π H)

def SmallHeight : Prop :=
  ∀ (m : ℕ → ℕ) (φ : E →+* Sequences K) (ψ : Ω →+* Sequences K)
    (y : ℕ → V.R →ₐ[K] K), StrictMono m → SmallMap m φ → (∀ e, ψ (κ₀ e) = φ e) →
    (∀ r, emit K (fun n => y n r) = ψ (V.ι r)) →
      Sublinear m (fun n => d.height (chartPoint V.i V.hi (y n)))

set_option maxHeartbeats 1000000 in
theorem small_height (setup : Setup) (hl : IsLine H)
    (hd : IntegralGenerators V.i V.hi V.ι d κ₀) : V.SmallHeight d := by
  intro m φ ψ y hm hφ hp hy
  obtain ⟨C,hC⟩ := chart_lower d setup hl hd
  obtain ⟨b,hb,hu⟩ := base_bound d _ ∅ setup hl hm hφ (chart_generators V.i V.hi ∅ V.ι d
    κ₀ φ ψ hp y hy (integral_generators V.i V.hi V.ι d κ₀ setup hl hd ∅))
  have ht : Sublinear m (d.total (fun n => chartPoint V.i V.hi (y n))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (sublinear_const hm C) hb
      (Eventually.of_forall fun n => div_le_div_of_nonneg_right (hC (y n)) (Nat.cast_nonneg _))
      (hu.mono fun n h => div_le_div_of_nonneg_right h (Nat.cast_nonneg _))
  have hn : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  simpa only [Metric.total,← mul_assoc,inv_mul_cancel₀ hn,one_mul] using
    ht.const_mul (Module.finrank ℚ K : ℝ)⁻¹

end Cover

namespace OverBase
local notation "valOf" => OAI.NumberTheory.Vojta.value

include τ in
theorem sections [Fintype I] [Algebra E Ω] [IsScalarTower E (RingOf E f.s l) Ω]
    (setup : Setup) : Nonempty (BaseSections V x) := by
  obtain ⟨A⟩ := RPH.ProjectiveLine.pencil
  obtain ⟨M,F,u,hF,hu,_⟩ := τ.segre A setup
  obtain ⟨H,hH,d,hi,t,ht,hr⟩ := V.normalized_family M F setup κ₀ hF
  choose s hs using fun i => hr (u i)
  exact ⟨⟨H,hH,d,hi,t,s,ht,fun i => (hs i).trans ((hu i).trans
    (IsScalarTower.algebraMap_apply E (RingOf E f.s l) Ω _).symm)⟩⟩

theorem section_ratio [Algebra E Ω] [IsScalarTower E (RingOf E f.s l) Ω]
    (setup : Setup) (T : BaseSections V x) :
    V.SmallHeight T.d ∧ ∀ i, valOf T.d.b (T.s i) V.fieldPoint trivial /
      valOf T.d.b T.t V.fieldPoint trivial = V.ι (τ.map (B.u i)) := by
  refine ⟨V.small_height T.d setup T.line T.generated,fun i => ?_⟩
  rw [T.ratio,(τ.coordinate i).1]
  exact IsScalarTower.algebraMap_apply E (RingOf E f.s l) Ω _

variable {M : Arithmetic V.π} {F : Family (V.i ≫ M.j) V.ι}

set_option maxHeartbeats 1500000 in
theorem auxiliary_heights (setup : Setup) {n : ℕ} {e : E} (D : V.Correction M F n e)
    {H : V.X.Modules} (b : Metric V.π H) (hH : IsLine H) (hb : V.IntegralNear b κ₀)
    (W : V.X.Opens) (hw : supp V.fieldPoint ∈ W) :
    ∃ (r : V.R) (hr : r ≠ 0), let Z := V.localize r hr
      (∀ z, Z.i z ∈ W) ∧ (τ.localize r hr).proj = τ.proj ∧
      Z.SmallHeight b ∧ Z.SmallHeight D.d := by
  obtain ⟨r,hr,h,h₀,h₁,_⟩ := V.auxiliary_open D b hb W hw
  let Z := V.localize r hr
  exact ⟨r,hr,h,rfl,Z.small_height b setup hH h₀,
    Z.small_height D.d setup ((setup.line _).pull M.j _ D.G.line) h₁⟩

end OverBase
end RPH.ModelHeight
