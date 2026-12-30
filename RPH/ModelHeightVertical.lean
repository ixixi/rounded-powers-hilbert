module

public import RPH.ModelHeightAuxiliary

@[expose] public section


/-! The extra generators ensure that the local equation of the
arithmetic section is divisible by the original auxiliary equation.
Replacing the latter section therefore preserves pole cancellation. -/
noncomputable section
open MvPolynomial
open scoped Classical
namespace RPH.ModelHeight.BaseForm
variable {α K E Ω C : Type} [Fintype α] [Field K] [Field E] [Field Ω] [Algebra K E]
    [Algebra E Ω] [CommRing C] [Algebra C Ω] [IsFractionRing C Ω] {x : α → E}

def order (b : BaseForm K x) : ℕ := Fintype.card α * b.N

variable (g : K →+* C) (u : α → C) (v : C)
    (hg : ∀ c, algebraMap C Ω (g c) = algebraMap E Ω (algebraMap K E c))
    (hu : ∀ i, algebraMap C Ω (u i) = algebraMap C Ω v * algebraMap E Ω (x i))

include hg hu in
omit [IsFractionRing C Ω] in
theorem common_value (b : BaseForm K x) :
    algebraMap C Ω (localValue g u (fun _ => v) b) =
      algebraMap E Ω (aeval x b.P) * algebraMap C Ω v ^ b.order := by
  rw [localValue,evaluate g u (fun _ => v) hg hu _ _ b.bound,Finset.prod_const,
    Finset.card_univ,order,pow_mul]

include hg hu in
theorem divides (b : BaseForm K x) (z : K) (r : Ω)
    {a c d e : C} (ha : IsUnit a)
    (hr : algebraMap C Ω a = algebraMap C Ω v * r)
    (hc : algebraMap C Ω c = algebraMap C Ω d * algebraMap E Ω (algebraMap K E z * aeval x b.P))
    (he : algebraMap C Ω e = algebraMap C Ω d * r ^ b.order) :
    localValue g u (fun _ => v) b ∣ c := by
  apply (ha.pow b.order).dvd_mul_right.mp
  refine ⟨g z * e,IsFractionRing.injective C Ω ?_⟩
  rw [map_mul,map_mul,common_value g u v hg hu,map_pow,hr,hc,map_mul,map_mul,hg,he,mul_pow]
  ring

include hg hu in
theorem replacement (T : Finset (BaseForm K x)) (m : ℕ) (z : K) (r ξ : Ω)
    {a c d e w q D : C} (ha : IsUnit a)
    (hr : algebraMap C Ω a = algebraMap C Ω v * r)
    (hc : algebraMap C Ω c = algebraMap C Ω d *
      algebraMap E Ω (algebraMap K E z * aeval x (aggregate T m).P))
    (he : algebraMap C Ω e = algebraMap C Ω d * r ^ (aggregate T m).order)
    (hq : algebraMap C Ω q = ξ * algebraMap C Ω
      (w^m * (∏ b ∈ T, localValue g u (fun _ => v) b) ^ m * D^m)) :
    ∃ q' : C, algebraMap C Ω q' = ξ * algebraMap C Ω (w^m * c * D^m) := by
  obtain ⟨j,hj⟩ := divides g u v hg hu (aggregate T m) z r ha hr hc he
  rw [aggregate_eq g u (fun _ => v) hg hu] at hj
  refine ⟨q * j,?_⟩
  rw [map_mul,hq,hj]
  simp only [map_mul]
  ring

end RPH.ModelHeight.BaseForm
