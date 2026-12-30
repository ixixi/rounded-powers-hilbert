module

public import RPH.BasePullSegre
public import RPH.BasePullEquations

@[expose] public section


/-! The selected integral generator defines the very same local
principal ideal as the pullback of the homogeneous base equation. -/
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

namespace Cover
variable {M : Arithmetic V.π} {F : Family (V.i ≫ M.j) V.ι}
    {U : V.X.Opens} [Nonempty U] (A : V.Coefficients M F U (inField σ U))

theorem Coefficients.denominator_unit (y : V.X) (hy : y ∈ U) {q : Ω}
    (h : F.Clears (fromStalk σ y).range q) :
    Related (fromStalk σ y) (inField σ U (A.coeff F.k)) q := by
  obtain ⟨hr,j,hj⟩ := h
  let t := inField σ U (A.coeff F.k)
  have h1 : t * F.w A.j = 1 := by unfold t; rw [← A.ratio,A.one,map_one]
  have h2 : t * F.w j ∈ (fromStalk σ y).range :=
    ⟨_,(fromStalk_germ σ hy _).trans (A.ratio j)⟩
  let _ := (fromStalk σ y).toAlgebra
  have := fraction_stalk σ y
  have eq : t * F.w j * (q * F.w A.j) = 1 := by
    rw [mul_comm q,mul_mul_mul_comm,h1,mul_comm (F.w j),hj,one_mul]
  obtain ⟨u,hu⟩ := related_unit (g := fromStalk σ y) (IsFractionRing.injective (O y) Ω) h2 (hr _) eq
  refine ⟨u,?_⟩
  change t = q * fromStalk σ y u
  rw [one_mul] at hu
  rw [← hu,mul_left_comm,hj,mul_one]

end Cover

namespace OverBase
variable [Fintype I] {v : B.X → I → E} (hβ : B.Compatible β) (hσ : Compatible V σ)
    (hv : ∀ y i, Infinity (fromStalk β y).range (x i) (v y i))
    {M : Arithmetic V.π} {F : Family (V.i ≫ M.j) V.ι} (setup : Setup)
include hβ hσ hv setup in
set_option maxHeartbeats 1500000 in
theorem correction
    (hF : F.Over κ₀) (hx : ∀ i, F.Has (κ₀ (x i)))
    (hc : ∀ (C : Subring Ω) (p : I → Ω), (∀ j, Infinity C (κ₀ (x j)) (p j)) →
      F.Clears C (∏ j, p j)) :
    let _ := ρ.toAlgebra
    ∀ b : BaseForm K x, ∃ D : V.Correction M F b.order (aeval x b.P),
      V.IntegralFamily M D.G D.d ∧
      ∀ (y : V.X), D.G.Clears (fromStalk σ y).range ((κ₀ (∏ i, v (τ.proj y) i))^b.order) := by
  intro _ b
  obtain ⟨A⟩ := ProjectiveLine.pencil
  obtain ⟨G,z,j,hz,hG,hj,hp,hd⟩ := Family.exact_polynomial A setup F hF M.base
    (V.field_model M) hx b
  have hn : G.w j ≠ 0 := by
    rw [hj]
    exact (map_ne_zero _).mpr (mul_ne_zero ((map_ne_zero _).mpr hz) b.nz)
  obtain ⟨d,hi,ht,hu⟩ := V.selected_integral M G setup hG j hn
  refine ⟨⟨G,d,j,hi,ht,z,hz,hj,hp⟩,hu,fun y => ?_⟩
  apply hd
  · rw [map_prod]
    exact hc _ _ (fun i => τ.infinity hβ hσ y (hv _ i))
  obtain ⟨r,hr⟩ := Base.homogeneous hv rfl hβ b (τ.proj y)
  refine ⟨_,(τ.stalk_proj hβ hσ y (B.constants _ z * r)).trans ?_⟩
  rw [map_mul,Base.constants_eq hβ,hr,map_mul,map_mul,map_mul,map_pow]
  change κ₀ (ρ z) * _ = _ * (κ₀ (ρ z) * _)
  ring

end OverBase
end RPH.ModelHeight
