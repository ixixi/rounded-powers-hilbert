module

public import RPH.ModelHeightComplex
public import RPH.ModelHeightJ

@[expose] public section


/-! Uniform control in a frame near the centre of a sequence of points
at an archimedean place follows from the given Hermitian continuity. -/
noncomputable section
open Filter CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Projection RPH.Laurent RPH.LogForm RPH.ModelHeight.Bounded RPH.Moving
open scoped Classical Topology
namespace RPH.ModelHeight.Cover
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    {H : V.X.Modules} (d : Metric V.π H)
    (x : ℕ → Pt V.π K) (y : V.X) (T : Finset (FinitePlace K))
local notation "valOf" => OAI.NumberTheory.Vojta.value

def FrameControl (v : Moving.Place T) : Prop :=
  ∃ (A : RationalFrame (V := V) (H := H)), y ∈ A.U ∧
    ∃ (c : ℝ), 0 < c ∧ ∀ᶠ n in atInfinity, ∃ hx : supp (x n).val ∈ A.U,
      ∀ r : K, r ≠ 0 →
        d.normAt (x n) r T v ≤ c * absolute v (r / A.value d (x n) hx)

set_option maxHeartbeats 800000 in
theorem arch_control (setup : Setup) (hl : IsLine H)
    (w : InfinitePlace K) (h : Around w.val (fun n => (x n).val) y) :
    FrameControl d x y T (.inl w) := by
  obtain ⟨U,hu,t,ht⟩ := (setup.line _).frame H hl y
  have : Nonempty U := ⟨⟨y,hu⟩⟩
  let A : RationalFrame (V := V) (H := H) := ⟨U,field_mem _,t,ht⟩
  obtain ⟨W,hW,hw,hU⟩ := exists_isAffineOpen_mem_and_subset (X := V.X) (U := U) (x := y) hu
  let i := hW.fromSpec
  have hi (z) : i z ∈ U := hU (hW.range_fromSpec.le (Set.mem_range_self z))
  obtain ⟨g,hg,hb⟩ := h _ i (hW.range_fromSpec.ge hw)
  let p n := w.embedding.comp (g n)
  have hp (r) : ∃ C : ℝ, ∀ᶠ n in atInfinity, ‖p n r‖ ≤ C := by
    obtain ⟨C,hC⟩ := (limited_coe w.val (fun n => g n r)).mp (hb r)
    refine ⟨C,?_⟩
    simpa only [p,RingHom.comp_apply,InfinitePlace.norm_embedding_eq] using! hC
  have he : ∀ᶠ n in atInfinity, (spMap (p n) ≫ i) ≫ V.π = spMap w.embedding := by
    filter_upwards [hg] with n hn
    rw [show p n = _ from rfl,← sp_comp,Category.assoc _ _ i,hn,Category.assoc,(x n).property]
    rw [show spMap (algebraMap K K) = 𝟙 _ from Spec.map_id _,Category.comp_id]
  let u (q : Γ(V.X,W) →+* ℂ) := d.H.scale (spMap q ≫ i) * ‖valOf d.b t (spMap q ≫ i) (hi _)‖
  obtain ⟨C,hC,hc⟩ := complex_bound p hp V.π i w.embedding he u
    (d.H.continuous _ t ht _ i hi _)
  refine ⟨A,hu,C,hC,?_⟩
  filter_upwards [hc,hg] with n hn heq
  have hx : supp (x n).val ∈ U := by
    rw [← heq]
    exact hi _
  have e : spMap (p n) ≫ i = spMap w.embedding ≫ (x n).val := by
    rw [show p n = _ from rfl,← sp_comp,Category.assoc,heq]
  obtain ⟨hy,hy'⟩ := (setup.fibre d.b (x n).val).natural w.embedding t hx
  have hC' : d.H.scale (spMap w.embedding ≫ (x n).val) * w (A.value d (x n) hx) ≤ C := by
    have hval (z : sp ℂ ⟶ V.X) (hz : supp z ∈ U)
        (e : z = spMap w.embedding ≫ (x n).val) :
        valOf d.b t z hz = w.embedding (A.value d (x n) hx) := by
      subst z
      exact hy'
    unfold u at hn
    erw [hval _ _ e,e,InfinitePlace.norm_embedding_eq] at hn
    exact hn
  refine ⟨hx,fun r _ => ?_⟩
  have hm := mul_le_mul_of_nonneg_right hC' (w.val.nonneg (r / A.value d (x n) hx))
  erw [mul_assoc,← map_mul,mul_div_cancel₀ _ (A.nonzero d setup _ hx)] at hm
  change d.H.scale _ * ‖w.embedding r‖ ≤ _
  rw [InfinitePlace.norm_embedding_eq]
  exact hm

end RPH.ModelHeight.Cover
