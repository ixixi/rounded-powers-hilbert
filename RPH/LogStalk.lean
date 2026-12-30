module

public import RPH.LogCenter
public import RPH.LogOpen

@[expose] public section


/-! Transfer of affine equations to the height-one stalk. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta IsLocalRing
open RPH.Box RPH.Moving RPH.Projection RPH.ModelHeight RPH.Laurent RPH.DivisorOrder
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω}
    {V : Cover f P ρ η} [Algebra K E] [Algebra E Ω] [Algebra K Ω]
    (F : ∀ y, LocalData V y) {C H : Type} [CommRing C] [Algebra C Ω]
    {r : Ideal C} {y : V.X} {e : Ω}

theorem stalk_dvr [IsDomain C] [IsNoetherianRing C] [IsIntegrallyClosed C]
    [IsFractionRing C Ω] [r.IsPrime] (hr : r.height = 1)
    (h : SameEquation F e r y) : IsDiscreteValuationRing (O y) := by
  obtain ⟨φ,_,hφ,hp,hf,_⟩ := h
  let _ := φ.toAlgebra
  let _ := (F y).oa
  have := (F y).frac
  have hi : Function.Injective (F y).embed := IsFractionRing.injective _ _
  have : IsLocalization.AtPrime (O y) r := by
    apply (isLocalization_iff _ _).mpr
    refine ⟨fun a => notMem_maximalIdeal.mp (mt (hp _) a.property),?_,?_⟩
    · intro z
      obtain ⟨a,ha,b,hb⟩ := hf z
      refine ⟨⟨b,⟨a,ha⟩⟩,hi ?_⟩
      change (F y).embed (z * φ a) = (F y).embed (φ b)
      rw [map_mul,hφ,hφ,mul_comm,hb]
    · intro a b hab
      have he : a = b := IsFractionRing.injective C Ω (by rw [← hφ,← hφ]; exact congrArg _ hab)
      exact ⟨1,by rw [he]⟩
  exact dvr r hr (O y)

def BoundaryEquation (D : C) (y : V.X) : Prop :=
  ∃ d : O y, idealAt V.D y = Ideal.span {d} ∧ (F y).embed d = algebraMap C Ω D

theorem off_boundary (h : SameEquation F e r y) {D : C} (hD : BoundaryEquation F D y)
    (hd : D ∉ r) : IsUnit (∏ j, (F y).d j) := by
  obtain ⟨φ,_,hφ,hp,_⟩ := h
  obtain ⟨d,he,hd'⟩ := hD
  let _ := (F y).oa
  have := (F y).frac
  have hi : Function.Injective (F y).embed := IsFractionRing.injective _ _
  have hd'' : d = φ D := hi (hd'.trans (hφ D).symm)
  rw [(F y).boundary,hd''] at he
  rw [← Ideal.span_singleton_eq_top,he,Ideal.span_singleton_eq_top]
  exact notMem_maximalIdeal.mp (mt (hp D) hd)

/-- On the parameter space write each rational function as a ratio
of two sections of the same degree, in each of the given frames. -/
def Denominators (Ω : Type) [Field Ω] (E : Type) [Field E] [Algebra E Ω]
    [Algebra C Ω] (A : H → C) : Prop :=
  ∀ b : E, ∃ t : H, ∃ n : C, algebraMap C Ω (A t) * algebraMap E Ω b = algebraMap C Ω n

theorem parameter_regular (h : SameEquation F e r y) {A : H → C} (hA : Denominators Ω E A)
    (ha : ∀ b, A b ∉ r) (u : E) : algebraMap E Ω u ∈ (F y).embed.range := by
  obtain ⟨φ,_,hφ,hp,_⟩ := h
  obtain ⟨b,n,hn⟩ := hA u
  exact regular_at_center φ _ hφ hp ⟨A b,ha b,n,hn⟩

end RPH.LogForm
