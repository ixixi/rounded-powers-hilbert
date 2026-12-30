module

public import RPH.LogOpen

@[expose] public section


/-! A finite family of base sections and one exponent suffice on every
normal affine open. The specialization uses a common local fraction
for the given rational function in the two charts. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.Box RPH.Moving RPH.Projection RPH.ModelHeight RPH.Laurent RPH.DivisorOrder
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω}
    {V : Cover f P ρ η} [Algebra K E] [Algebra E Ω] [Algebra K Ω]

section Global
variable (F : ∀ y, LocalData V y) {I H : Type} [Fintype I]
    (C : I → Type) [∀ i, CommRing (C i)] [∀ i, IsDomain (C i)]
    [∀ i, IsNoetherianRing (C i)] [∀ i, IsIntegrallyClosed (C i)]
    [∀ i, Algebra (C i) Ω] [∀ i, IsFractionRing (C i) Ω]
    (e : I → Ω) (D : ∀ i, C i) (A : ∀ i, H → C i)

/-- The three classes of poles on the model are distinguished before
choosing the auxiliary divisor. -/
theorem cover_equations
    (hm : ∀ i (p : Ideal (C i)), p.IsMaximal → ∃ y, SameEquation F (e i) p y)
    (hp : ∀ i (p : Ideal (C i)), p.IsPrime → p.height = 1 → ¬LocalFraction p η →
      D i ∉ p → (∀ b, A i b ∉ p) → ∃ y, SameEquation F (e i) p y ∧ (F y).Adapted) :
    ∃ (s : Finset H) (m : ℕ) (w q : ∀ i, C i), ∀ i,
      let g := algebraMap (C i) Ω
      g (w i) = e i ∧
      g (q i) = V.ι V.ξ * g (w i ^ m * (∏ b ∈ s, A i b) ^ m * D i ^ m) := by
  choose w hw using fun i => (show ∃ u : C i, algebraMap (C i) Ω u = e i from
    regular_on_open F (hm i))
  have hor (i) (p : Ideal (C i)) (h : p.IsPrime) (hh : p.height = 1)
      (hl : ¬LocalFraction p η) (he : w i ∉ p) (hd : D i ∉ p) : ∃ b, A i b ∈ p := by
    by_contra! ha
    obtain ⟨y,hy,hz⟩ := hp i p h hh hl hd ha
    rw [← hw i] at hy
    exact he (exceptional_mem F hy hz)
  obtain ⟨s,m,h⟩ := global_pole_bound C η w D A hor
  choose q hq using fun i => (show ∃ u : C i, algebraMap (C i) Ω u =
    η * algebraMap (C i) Ω (w i) ^ m * algebraMap (C i) Ω ((∏ b ∈ s, A i b) ^ m) *
      algebraMap (C i) Ω (D i) ^ m from h i)
  refine ⟨s,m,w,q,fun i => ⟨hw i,?_⟩⟩
  simp only [hq i,V.pole,map_mul,map_pow,mul_assoc]

end Global

section Model
variable {C L : Type} [CommRing C] [Field L] [Algebra C L] [IsFractionRing C L]
    (v : FinitePlace K) (j t u : K) (ξ : L) (e a d q : C)

/-- On a good model all four regular equations belong to a common ring
of definition. Their values at the extended point agree with the
selected model frames, with unit factors for H₀ and D. -/
def OnModel : Prop :=
  ∃ (R : Subring C) (φ : C →+* Kv v.maximalIdeal),
    (∀ b ∈ R, φ b ∈ Ov v.maximalIdeal) ∧ e ∈ R ∧ a ∈ R ∧ d ∈ R ∧ q ∈ R ∧
    ∃ (h δ : (Ov v.maximalIdeal)ˣ),
      let g := algebraMap K (Kv v.maximalIdeal)
      φ e = g j * (h.val : Kv v.maximalIdeal) ∧ φ a = g t ∧ φ d = (δ.val : Kv v.maximalIdeal) ∧
      ∃ n z : C, φ z ≠ 0 ∧ algebraMap C L n = ξ * algebraMap C L z ∧ φ n = g u * φ z

theorem specialize_pole (m : ℕ) (h : OnModel v j t u ξ e a d q)
    (he : algebraMap C L q = ξ * algebraMap C L (e ^ m * a * d ^ m)) :
    IntegralValues v j t u m m := by
  obtain ⟨R,φ,hφ,hr,ha,_,hq,h,δ,h₁,h₂,h₃,n,z,hz,hn,hn'⟩ := h
  refine ⟨h,δ,h₁ ▸ hφ _ hr,h₂ ▸ hφ _ ha,?_⟩
  have eq : q * z = n * (e ^ m * a * d ^ m) := by
    apply IsFractionRing.injective C L
    rw [map_mul,he,map_mul _ n,hn]
    ring
  have heq := congrArg φ eq
  simp only [map_mul,map_pow,h₁,h₂,h₃,hn'] at heq
  have hx : φ q = algebraMap K (Kv v.maximalIdeal) u *
      (algebraMap K (Kv v.maximalIdeal) j * (h.val : Kv v.maximalIdeal)) ^ m *
      algebraMap K (Kv v.maximalIdeal) t * (δ.val : Kv v.maximalIdeal) ^ m := by
    apply mul_right_cancel₀ hz
    rw [heq]
    ring
  rw [← hx]
  exact hφ _ hq

end Model
end RPH.LogForm
