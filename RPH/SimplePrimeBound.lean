module

public import RPH.SimplePrimeApply
public import RPH.SimplePrimeConclude

@[expose] public section


/-! The parameter sequence is fixed before choosing any initial set of places.
After enlargement, both applications use precisely the same sections. -/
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
open RPH.GenericObservations RPH.GenericBounds
variable [Algebra (TorusField E f.s l) Ω]
    [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω]
local notation "R₀" => RingOf E f.s l
local notation "κ₀" => RingHom.comp (algebraMap R₀ Ω) (algebraMap E R₀)

set_option maxHeartbeats 1650000 in
theorem twin_specialize (setup : Setup) (theoremA : Truncated) (Y : Extra V)
    (z : ℕ → Fin k → ℤ) (m : ℕ → ℕ) (hm : StrictMono m)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))))
    (φ : E →+* Sequences K) (hφ : ∀ a, φ (ρ a) = emit K (fun _ => a)) (hs : SmallMap m φ)
    (τ : Ω →+* Sequences K) (hτ : ∀ y, τ (algebraMap R₀ Ω y) = observe f φ P z m y)
    (b₀ : ℕ → ℤ) (hne : ∀ᶠ n in atTop, b₀ n ≠ 0)
    (hi : τ η = emit K (fun n => (b₀ n : K)⁻¹)) (T : Finset (FinitePlace K))
    (h : TwinSections Y T) {H : V.X.Modules} (hh : IsLine H) (hbig : Big V.π H)
    (a₀ : Metric V.π H) (h₂ : IntegralGenerators V.i V.hi V.ι a₀ (RingHom.id Ω)) :
    ∃ S : Finset (FinitePlace K), T ⊆ S ∧ Weighted.Admissible f S ∧
      (∀ᶠ n in atTop, b₀ n ≠ 0) ∧ ∃ u, Sublinear m u ∧ ∀ᶠ n in atTop,
        away S (fun v => -Real.log (v (b₀ n : K))) / (Module.finrank ℚ K : ℝ) ≤
          lograd (b₀ n) + u n := by
  obtain ⟨B,A,hb,ha,d,d',b,e,h₀,h₁,S,ht,hS,r,r₁,s,t,C,M,M',N,hM,hM',hp⟩ := h
  refine ⟨S,ht,hS,hne,?_⟩
  have hbase (y : E) : τ (κ₀ y) = φ y := by
    rw [RingHom.comp_apply,hτ,observe,eval_constant]
  obtain ⟨x,hx,hn,hv⟩ := affine_points f P z m φ τ hτ V.ι V.inj
    (fun a => by rw [V.hc,hbase,hφ]) V.u V.hu
  have ht' : ∀ᶠ n in atTop, ∀ a ∈ f.support, x n (V.tor a) = atT f (m n) a := by
    refine (eventually_all_finite f.support.finite_toSet).mpr fun w hw => emit_eq.mp ?_
    rw [hx,V.ht w hw,hτ,observe,eval_torus]
    rfl
  have hi' : ∀ᶠ n in atTop, x n V.ξ = (b₀ n : K)⁻¹ := by
    apply emit_eq.mp
    rw [hx,V.pole,hi]
  obtain ⟨hv₀,hv₁⟩ := twin_count setup theoremA Y z m b₀ hne x hv hi' hn S hS hh hbig a₀ d d'
  have log := (setup.variety V.π).log V.sm
  have hl := (log.canonical V.D (log.snc V.D V.snc)).1
  have hl' := (log.canonical Y.D (log.snc Y.D Y.snc)).1
  have hg := (IntegralObservation.costs f P φ hm hs z he τ hτ).1
  refine twin_conclusion d d' b e a₀ (fun n => chartPoint V.i V.hi (x n)) S f P z m
    (r ∘ x) (r₁ ∘ x) (s ∘ x) (t ∘ x) (fun n => x n V.ξ) b₀ setup hl hl' hb ha hh hm he hs hg
    (chart_generators V.i V.hi S V.ι b κ₀ φ τ hbase x hx
      (integral_generators V.i V.hi V.ι b κ₀ setup hb h₀ S))
    (chart_generators V.i V.hi S V.ι e κ₀ φ τ hbase x hx
      (integral_generators V.i V.hi V.ι e κ₀ setup ha h₁ S))
    (chart_generators V.i V.hi S V.ι a₀ (RingHom.id Ω) τ τ (fun _ => rfl) x hx
      (integral_generators V.i V.hi V.ι a₀ (RingHom.id Ω) setup hh h₂ S))
    hv₀ hv₁ (C := C) (N := N) hM hM' ?_ hi' hne
  filter_upwards [hv,ht'] with n hn hn'
  obtain ⟨hr,hr₁,hs',ht,hreg,hb,hb',he⟩ := hp (x n)
  refine ⟨hr,hr₁,hs',ht,hreg ?_,?_,?_,he⟩
  · intro v hv j
    rw [hn j]
    cases j with
    | inl j =>
      change v.val (f.value (direction j) ^ m n) ≤ 1
      rw [map_pow,hS _ hv,one_pow]
    | inr j =>
      have hna : IsNonarchimedean v.val := fun i j => v.add_le i j
      exact hna.apply_intCast_le_one (map_zero_le v.val 1) (map_one v.val) (map_neg_eq_map v.val)
  · intro w
    have htr := translated_value f P V.u V.tor (x n) (m n) z (fun j => hn (.inr j)) hn'
    simpa only [Function.comp_apply,htr,infinityFactor] using hb w
  · intro w
    have htr := translated_value f P V.u V.tor (x n) (m n) z (fun j => hn (.inr j)) hn'
    simpa only [Function.comp_apply,htr,infinityFactor] using hb' w

set_option maxHeartbeats 1700000 in
/-- Truncation for an integer observation of any squarefree Laurent polynomial. -/
theorem prime_bound (f : LocalFrame a K) (setup : Setup) (theoremA : Truncated)
    (hreg : RegularFactorial) : PrimeBound f := by
  intro c _ p l P z m hm he E _ _ ρ φ hρ hφ hs G hG hsq b hb T
  obtain ⟨hne,τ,hτ,hi⟩ := observe_reciprocal f P φ z ρ hφ hm he hs G hG b hb
  obtain ⟨V,Y,h,H,hh,hbig,a₀,h₂⟩ := twin_model (Ω := TorusField E f.s l) f P setup hreg ρ hρ
    G hsq (fun a => ⟨a,rfl⟩) T
  exact twin_specialize setup theoremA Y z m hm he φ hφ hs τ hτ b hne hi T h hh hbig a₀ h₂

end RPH.SimplePrime
