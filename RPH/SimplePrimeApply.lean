module

public import RPH.SimplePrimeObserve

@[expose] public section


/-! Both uses of the truncated inequality are made on the same K-points. -/
noncomputable section
open Filter NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.Projection RPH.ModelHeight RPH.Parameters RPH.GenericGerms RPH.GenericLaurent RPH.Laurent
open RPH.Series RPH.LogForm RPH.Box RPH.VojtaUse RPH.GenericIndependence
open scoped Classical
namespace RPH.SimplePrime
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper ProjectiveLine.chart_open ProjectiveLine.proper
variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}

set_option maxHeartbeats 1200000 in
theorem twin_count (setup : Setup) (theoremA : Truncated) (Y : Extra V)
    (z : ℕ → Fin k → ℤ) (m : ℕ → ℕ) (b : ℕ → ℤ) (hne : ∀ᶠ n in atTop, b n ≠ 0)
    (x : ℕ → V.R →ₐ[K] K)
    (hx : ∀ᶠ n in atTop, ∀ j, x n (V.u j) = ModelHeight.value f P z m n j)
    (hi : ∀ᶠ n in atTop, x n V.ξ = (b n : K)⁻¹)
    (hn : ∀ r, r ≠ 0 → ∀ᶠ n in atTop, x n r ≠ 0)
    (S : Finset (FinitePlace K)) (hS : Weighted.Admissible f S)
    {H : V.X.Modules} (hh : IsLine H) (hbig : Big V.π H)
    (a₀ : Metric V.π H) (d : Metric V.π (logCanonicalBundle V.π V.D))
    (d' : Metric V.π (logCanonicalBundle V.π Y.D)) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ n in atTop,
      d.height (chartPoint V.i V.hi (x n)) ≤ ε * a₀.height (chartPoint V.i V.hi (x n)) + C) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ n in atTop,
      d'.height (chartPoint V.i V.hi (x n)) ≤
        lograd (b n) + ε * a₀.height (chartPoint V.i V.hi (x n)) + C) := by
  refine ⟨ModelHeight.bound setup f P z m V.i V.hi V.u x V.q (fun _ => ProjectiveLine.chart)
    V.hq hx S hS theoremA V.D V.snc V.boundary H hh hbig d a₀ hn,?_⟩
  exact radical_bound f P z m V.i V.hi (fun j => Option.elim j V.ξ V.u) x
    (fun j => Option.elim j Y.q V.q) b (by intro j; cases j; exact Y.hq; exact V.hq _)
    hx hi setup theoremA S hS Y.D Y.snc Y.boundary H hh hbig d' a₀ hn hne

end RPH.SimplePrime
