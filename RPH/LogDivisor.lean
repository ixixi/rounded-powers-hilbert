module

public import RPH.LogCartier

@[expose] public section


/-! The actual effective Cartier divisor for each translate. Its ideal
is specified in every stalk by the logarithmic determinant with the
full multiplicities at infinity. -/
noncomputable section
open Filter Topology NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.Projection RPH.ModelHeight RPH.Laurent RPH.Series
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {Ω : Type} [Field Ω]

theorem local_effective {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (σ : X.functionField ≃+* Ω) (p : ∀ y : X, O y)
    (hp : ∀ y, fromStalk σ y (p y) ≠ 0)
    (y : X) (h : ∃ e : Ω, ∀ᶠ z in 𝓝 y, Related (fromStalk σ z) e (fromStalk σ z (p z))) :
    ∃ U : X.affineOpens, y ∈ U.1 ∧ ∃ s : Γ(X,U.1),
      s ≠ 0 ∧ ∀ z (hz : z ∈ U.1),
        Ideal.span {X.presheaf.germ _ z hz s} = Ideal.span {p z} := by
  obtain ⟨e,he⟩ := h
  obtain ⟨u,hu⟩ := he.self_of_nhds
  obtain ⟨U,hy,r,hr⟩ := X.presheaf.exists_germ_eq (p y * u : O y)
  have : Nonempty U := ⟨⟨y,hy⟩⟩
  have hf : inField σ U r = e := by rw [← fromStalk_germ σ hy,hr,map_mul,hu]
  obtain ⟨W,hw,hW,hy'⟩ := mem_nhds_iff.mp he
  obtain ⟨T,ht,hyT,hsub⟩ := exists_isAffineOpen_mem_and_subset (X := X)
    (x := y) (U := U ⊓ ⟨W,hW⟩) ⟨hy,hy'⟩
  let j : T ⟶ U := homOfLE (hsub.trans inf_le_left)
  let s := X.presheaf.map j.op r
  have H (z : X) (hz : z ∈ T) : fromStalk σ z (X.presheaf.germ T z hz s) = e := by
    rw [show s = X.presheaf.map j.op r from rfl,X.presheaf.germ_res_apply]
    exact (fromStalk_germ σ (j.le hz) r).trans hf
  refine ⟨⟨T,ht⟩,hyT,s,?_,fun z hz => ?_⟩
  · intro hs
    have hne : e ≠ 0 := by rw [hu]; exact mul_ne_zero (hp _) ((u.isUnit.map _).ne_zero)
    apply hne
    rw [← H y hyT,hs,map_zero,map_zero]
  · obtain ⟨v,hv⟩ := hw (hsub hz).2
    let _ := (fromStalk σ z).toAlgebra
    have := fraction_stalk σ z
    apply Eq.symm
    apply Ideal.span_singleton_eq_span_singleton.mpr
    refine ⟨v,IsFractionRing.injective (O z) Ω ?_⟩
    change fromStalk σ z _ = fromStalk σ z _
    rw [map_mul,H z hz,hv]

variable {K E : Type} [Field K] [NumberField K] [Field E]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    [Algebra K E] [Algebra E Ω] [Algebra K Ω]
    [IsScalarTower E (RingOf E f.s l) Ω] [IsScalarTower K E Ω]
    [Algebra (TorusField E f.s l) Ω] [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω]
    (F : ∀ y, LocalData V y) (v : RPH.Place K)

theorem coefficient_nonzero (y : V.X) : (F y).embed (coefficient F v y) ≠ 0 := by
  rw [coefficient_eq,map_prod]
  apply mul_ne_zero (F y).j_ne_zero
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  let _ := (F y).oa
  have := (F y).frac
  rcases infinity_chart (F y).prime ((F y).affine v i) with ⟨h,_⟩|⟨h,_⟩
  · exact h.symm ▸ one_ne_zero
  · exact left_ne_zero_of_mul_eq_one h

theorem chart_cartier (σ : V.X.functionField ≃+* Ω) (hσ : Compatible V σ)
    (hρ : ρ = algebraMap K E) (setup : Setup) {n : ℕ} {u : Fin n → E}
    (he : ∀ y, (F y).embed = fromStalk σ y)
    (hc : ∀ y, JEquation σ u y (F y).j) :
    ∃ D : V.X.IdealSheafData, IsEffectiveCartier D ∧
      ∀ y, idealAt D y = Ideal.span {coefficient F v y} := by
  have := LocallyOfFiniteType.isLocallyNoetherian V.π
  have := QuasiCompact.compactSpace_of_compactSpace V.π
  apply effective_glue
  intro y
  apply local_effective σ (coefficient F v) (fun z => by rw [← he]; exact coefficient_nonzero F v z)
  obtain ⟨e,he'⟩ := chart_near σ hσ hρ setup F he hc v y
  refine ⟨e,?_⟩
  filter_upwards [he'] with z hz
  rw [← he,coefficient_eq]
  rw [← he] at hz
  exact hz

end RPH.LogForm
