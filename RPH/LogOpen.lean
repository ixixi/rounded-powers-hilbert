module

public import RPH.LogCover
public import RPH.LogJacobian
public import RPH.LogGlobal

@[expose] public section


/-! Compare the equations in the stalk with equations in the function
field in frames on normal affine opens. -/
noncomputable section
open Module NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.Box RPH.Moving RPH.Projection RPH.ModelHeight RPH.Laurent RPH.DivisorOrder
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω}
    {V : Cover f P ρ η} [Algebra K E] [Algebra E Ω] [Algebra K Ω]

namespace LocalData
variable {y : V.X} (B : LocalData V y)

def zeroEquation : Ω := B.j * B.embed (∏ i, B.h₀ i)

/-- Adapted target parameters at an interior horizontal pole. The two
possibilities are ramification of a parameter and contraction into the
intersection of two parameter hypersurfaces. -/
def Adapted : Prop :=
  let _ := B.ka
  let ι := Slots (Fin B.n) f.s l
  ∃ (t : Fin f.s → (O y)ˣ) (z : Fin l → O y),
    torusIn E Ω l = (fun i => B.embed (t i)) ∧ affineIn E Ω f.s = B.embed ∘ z ∧
    ∃ (x : ι → O y) (M : Matrix ι ι (O y)), IsUnit M.det ∧
      jacobian B.b x = M * jacobian B.b (coordinates B.x t z) ∧
      ∃ π ∈ IsLocalRing.maximalIdeal (O y),
        (∃ (i : ι) (u : O y) (e : ℕ), 1 < e ∧ x i = u * π ^ e) ∨
        (∃ i j, i ≠ j ∧ π ∣ x i ∧ π ∣ x j)

theorem exceptional (h : B.Adapted) :
    ∃ z ∈ IsLocalRing.maximalIdeal (O y), B.embed z = B.zeroEquation := by
  let _ := B.ka
  let _ := B.oa
  have := B.tower
  have := B.frac
  obtain ⟨t,z,ht,hz,x,M,hM,hx,π,hπ,h⟩ := h
  have he : B.j = interior B.d B.b B.x t z B.r B.a₀ := by
    unfold j
    rw [ht,hz]
    rfl
  have hj : ∃ w : O y, B.j = B.embed (π*w) := by
    rw [he]
    rcases h with ⟨i,u,e,hep,hi⟩ | ⟨i,j,hij,hi,hj⟩
    · obtain ⟨w,hw⟩ := ramified_zero B.d B.b B.x t z x M hM hx B.cleared i u π hep hi
      obtain ⟨a,ha⟩ := dvd_pow_self π (show e - 1 ≠ 0 by omega)
      refine ⟨a*w,?_⟩
      rw [hw,ha,mul_assoc]
      rfl
    exact contracted_zero B.d B.b B.x t z x M hM hx B.cleared hij π hi hj
  obtain ⟨w,hw⟩ := hj
  refine ⟨π*w*(∏ i, B.h₀ i),Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hπ),?_⟩
  rw [zeroEquation,hw,← map_mul]

end LocalData

variable (F : ∀ y, LocalData V y) {C : Type} [CommRing C] [Algebra C Ω]

/-- The matching of frames in the stalk, up to a change by a unit. -/
def SameEquation (e : Ω) (p : Ideal C) (y : V.X) : Prop :=
  ∃ (φ : C →+* O y) (u : (O y)ˣ),
    (∀ a, (F y).embed (φ a) = algebraMap C Ω a) ∧
    (∀ a, φ a ∈ IsLocalRing.maximalIdeal (O y) → a ∈ p) ∧
    (∀ z, LocalFraction p ((F y).embed z)) ∧
    e = (F y).zeroEquation * (F y).embed u

theorem regular_on_open {e : Ω} (h : ∀ p : Ideal C, p.IsMaximal → ∃ y, SameEquation F e p y) :
    e ∈ (algebraMap C Ω).range := by
  by_contra hn
  have hne : polarIdeal (D := C) e ≠ ⊤ := by
    intro ht
    obtain ⟨z,hz⟩ := (Ideal.eq_top_iff_one _).mp ht
    exact hn ⟨z,by simpa using hz.symm⟩
  obtain ⟨p,hp,hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨y,_,u,_,_,hl,he⟩ := h p hp
  obtain ⟨z,hz⟩ := (F y).regular_zero
  have hz' : (F y).embed (z*u) = e := by rw [he,LocalData.zeroEquation,map_mul,hz]
  have hh := hl (z*u)
  rw [hz'] at hh
  obtain ⟨a,ha,hb⟩ := hh
  exact ha (hle hb)

theorem exceptional_mem {e : C} {p : Ideal C} {y : V.X}
    (h : SameEquation F (algebraMap C Ω e) p y) (hy : (F y).Adapted) : e ∈ p := by
  obtain ⟨φ,u,hφ,hp,_,he⟩ := h
  obtain ⟨z,hz,hz'⟩ := (F y).exceptional hy
  have hi : Function.Injective (F y).embed := by
    let _ := (F y).oa
    have := (F y).frac
    exact IsFractionRing.injective _ _
  apply hp
  have eq : φ e = z*u := hi (by rw [hφ,he,map_mul,hz'])
  rw [eq]
  exact Ideal.mul_mem_right _ _ hz

end RPH.LogForm
