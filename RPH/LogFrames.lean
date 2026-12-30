module

public import RPH.LogStalk
public import RPH.LogHorizontal
public import RPH.LogConnect

@[expose] public section


/-! The hypotheses on the affine frames make no reference to a pole, a
Jacobian zero, or an adapted system of parameters. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.Box RPH.Moving RPH.Projection RPH.ModelHeight RPH.Laurent RPH.DivisorOrder RPH.Series
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper

variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω}
    {V : Cover f P ρ η} [Algebra K E] [Algebra E Ω] [Algebra K Ω]
    [IsScalarTower K E Ω] [IsScalarTower E (RingOf E f.s l) Ω]
    [Algebra (TorusField E f.s l) Ω] [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω]
    (F : ∀ y, LocalData V y) {I H : Type}
    (h : BranchPurity) (q : Ideal (integralClosure (RingOf E f.s l) Ω)) [q.IsPrime]
    (hq : q.height = 1) (hn : ¬ Algebra.IsEtaleAt (RingOf E f.s l) q)
    (hr : ∀ r : Ideal (integralClosure (RingOf E f.s l) Ω), r.IsPrime →
      r.height = 1 → r ≠ q → LocalFraction r η)
include h hq hn hr

set_option maxHeartbeats 700000 in
theorem horizontal_adapted {C : Type} [CommRing C] [Algebra C Ω] [IsDomain C]
    [IsNoetherianRing C] [IsIntegrallyClosed C] [IsFractionRing C Ω]
    {r : Ideal C} [r.IsPrime] (h1 : r.height = 1) (hu : ¬LocalFraction r η)
    {e : Ω} {y : V.X} (he : SameEquation F e r y)
    {D : C} (hD : BoundaryEquation F D y) (hd : D ∉ r)
    {A : H → C} (hA : Denominators Ω E A) (ha : ∀ b, A b ∉ r) :
    (F y).Adapted := by
  let B := F y
  let _ := B.ka
  let _ := B.oa
  have := B.tower
  have := B.frac
  have := stalk_dvr F h1 he
  have hη : η ∉ (algebraMap (O y) Ω).range := by
    obtain ⟨_,_,_,_,hf,_⟩ := he
    rintro ⟨z,hz⟩
    exact hu ((congrArg (LocalFraction r) hz).mp (hf z))
  have hd' := off_boundary F he hD hd
  choose t ht using fun j => unit_off_boundary B.d hd' (B.t j)
  choose z hz using fun j => (show ∃ u, B.embed u = affineIn E Ω (l := l) f.s j from
    regular_off_boundary B.d hd' (B.zero j))
  have ht' : torusIn E Ω l = fun i => B.embed (t i) := funext ht
  have hz' : affineIn E Ω f.s = B.embed ∘ z := (funext hz).symm
  exact ⟨t,z,ht',hz',interior_parameters h q hq hn η hη hr (parameter_regular F he hA ha)
    B.b B.x t z B.base B.independent B.pullback ht' hz'⟩

variable [Fintype I] (C : I → Type) [∀ i, CommRing (C i)] [∀ i, Algebra (C i) Ω]
    [∀ i, IsDomain (C i)] [∀ i, IsFractionRing (C i) Ω]
    [∀ i, IsNoetherianRing (C i)] [∀ i, IsIntegrallyClosed (C i)]

theorem sections_of_frames (e : I → Ω) (D : ∀ i, C i) (A : ∀ i, H → C i)
    (hf : ∀ i (r : Ideal (C i)), r.IsPrime →
      ∃ y, SameEquation F (e i) r y ∧ BoundaryEquation F (D i) y)
    (ha : ∀ i, Denominators Ω E (A i))
    (models : ∀ (s : Finset H) (m : ℕ) (w u : ∀ i, C i),
      (∀ i, let g := algebraMap (C i) Ω
            g (w i) = e i ∧ g (u i) = V.ι V.ξ * g (w i ^ m * (∏ b ∈ s, A i b) ^ m * D i ^ m)) →
      Nonempty (ModelData F C w (fun i => (∏ b ∈ s, A i b) ^ m) D u)) : V.Sections := by
  apply sections F C e D A _ _ models
  · intro i r hmax
    obtain ⟨y,he,_⟩ := hf i r hmax.isPrime
    exact ⟨y,he⟩
  · intro i r hp h1 hu hd hb
    obtain ⟨y,he,hD⟩ := hf i r hp
    exact ⟨y,he,horizontal_adapted F h q hq hn hr h1 hu he hD hd (ha i) hb⟩

end RPH.LogForm
