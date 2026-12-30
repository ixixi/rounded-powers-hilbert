module

public import RPH.BasePullStalk

@[expose] public section


/-! Differential frames on the smooth parameter model.
Their generators and the coefficients of their dual derivations
extend simultaneously to a neighborhood. -/
noncomputable section
open Module Filter Topology CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.LogForm
namespace RPH.ModelHeight.Base
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Base.ring Base.alg Base.ft Base.dom Base.integral Base.op Base.proper Base.sm
variable {K E I : Type} [Field K] [Field E] {ρ : K →+* E} {x : I → E}
    {B : Base ρ x} {β : B.X.functionField ≃+* E}

def sectionConstants (B : Base ρ x) (U : B.X.Opens) : K →+* Γ(B.X,U) :=
  (B.X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp
    (B.π.appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom)

theorem germ_constants {U : B.X.Opens} {y : B.X} (hy : y ∈ U) (c : K) :
    B.constants y c = B.X.presheaf.germ U y hy (B.sectionConstants U c) := by
  unfold constants sectionConstants
  simp only [RingHom.comp_apply]
  exact (B.X.presheaf.germ_res_apply (homOfLE (le_top : U ≤ ⊤)) y hy _).symm

theorem smooth_open {U : B.X.Opens} (ha : IsAffineOpen U) :
    let _ := (B.sectionConstants U).toAlgebra
    Algebra.Smooth K Γ(B.X,U) := by
  let _ := (B.sectionConstants U).toAlgebra
  let e := (Scheme.ΓSpecIso (.of K)).inv
  have he : e.hom.Smooth := RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso e)
  have hg := B.π.smooth_appLE (isAffineOpen_top _) ha (by simp)
  exact RingHom.smooth_algebraMap.mp (he.comp hg)

theorem smooth_local (B : Base ρ x) (y : B.X) :
    let _ := (B.constants y).toAlgebra
    Algebra.FormallySmooth K (O y) ∧ Algebra.EssFiniteType K (O y) := by
  let _ := (B.constants y).toAlgebra
  obtain ⟨U,ha,hy,_⟩ := exists_isAffineOpen_mem_and_subset (X := B.X)
    (x := y) (U := ⊤) trivial
  let _ := (B.sectionConstants U).toAlgebra
  let _ := B.X.presheaf.algebra_section_stalk (⟨y,hy⟩ : U)
  have : IsScalarTower K Γ(B.X,U) (O y) := .of_algebraMap_eq (germ_constants hy)
  have := smooth_open ha
  have := ha.isLocalization_stalk ⟨y,hy⟩
  let p := (ha.primeIdealOf ⟨y,hy⟩).asIdeal
  have := Algebra.EssFiniteType.of_isLocalization (O y) p.primeCompl
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := O y) p.primeCompl
  exact ⟨Algebra.FormallySmooth.comp K Γ(B.X,U) _,Algebra.EssFiniteType.comp K Γ(B.X,U) _⟩

variable [Algebra K E] (hβ : B.Compatible β) (hρ : ρ = algebraMap K E)
include hβ hρ

theorem frame_at [CharZero K] {n : ℕ} {u : Fin n → E} (hu : IsTranscendenceBasis K u)
    (y : B.X) : ∃ b : Basis (Fin n) E (KaehlerDifferential K E),
      DifferentialFrame (fromStalk β y).range b := by
  let _ := (B.constants y).toAlgebra
  let _ := (fromStalk β y).toAlgebra
  have : IsScalarTower K (O y) E := .of_algebraMap_eq fun c =>
    ((constants_eq hβ y c).trans (DFunLike.congr_fun hρ c)).symm
  have := fraction_stalk β y
  obtain ⟨hs,hf⟩ := smooth_local B y
  have : Module.Free (O y) (KaehlerDifferential K (O y)) :=
    Module.free_of_flat_of_isLocalRing
  let b := Module.Free.chooseBasis (O y) (KaehlerDifferential K (O y))
  obtain ⟨e,_⟩ := differential_basis hu
  have := LocallyOfFiniteType.isLocallyNoetherian B.π
  obtain ⟨v,d,_,hd,_⟩ := extend_parameters (b.reindex ((genericFrame E b).indexEquiv e))
  exact ⟨_,exact_generic_frame d v hd⟩

theorem nearby_deriv (y : B.X) (δ : Derivation K E E)
    (hδ : ∀ t ∈ (fromStalk β y).range, δ t ∈ (fromStalk β y).range) :
    ∀ᶠ z in 𝓝 y, ∀ t ∈ (fromStalk β z).range, δ t ∈ (fromStalk β z).range := by
  obtain ⟨U,ha,hy,_⟩ := exists_isAffineOpen_mem_and_subset (X := B.X)
    (x := y) (U := ⊤) trivial
  have : Nonempty U := ⟨⟨y,hy⟩⟩
  let _ := (B.sectionConstants U).toAlgebra
  have := smooth_open ha
  obtain ⟨s,hs⟩ := (inferInstance : Algebra.FiniteType K Γ(B.X,U)).out
  have H (t : Γ(B.X,U)) : ∀ᶠ z in 𝓝 y, δ (inField β U t) ∈ (fromStalk β z).range :=
    nearby β (hδ _ ⟨_,fromStalk_germ β hy t⟩)
  have hc (c : K) : inField β U (algebraMap K Γ(B.X,U) c) = algebraMap K E c := by
    rw [← fromStalk_germ β hy]
    exact (congrArg (fromStalk β y) (germ_constants hy c).symm).trans
      ((constants_eq hβ y c).trans (DFunLike.congr_fun hρ c))
  filter_upwards [U.isOpen.mem_nhds hy,(eventually_all_finset s).mpr (fun t _ => H t)]
    with z hz h
  exact derivation_stalk β ha ⟨z,hz⟩ δ
    (derivation_algebra (inField β U) (fromStalk β z).range
      (fun t => ⟨_,fromStalk_germ β hz t⟩) hc δ s hs h)

theorem frame_near {n : ℕ} (y : B.X) {b : Basis (Fin n) E (KaehlerDifferential K E)}
    (hb : DifferentialFrame (fromStalk β y).range b) :
    ∀ᶠ z in 𝓝 y, DifferentialFrame (fromStalk β z).range b := by
  choose v hv he using hb.2
  filter_upwards [eventually_all.mpr (fun i =>
    nearby_deriv hβ hρ y (dualDeriv b i) (fun t ht => hb.1 _ ht i)),
    eventually_all.mpr (fun i => nearby β (hv i))] with z hz h
  exact ⟨fun t ht i => hz i t ht,fun i => ⟨v i,h i,he i⟩⟩

end RPH.ModelHeight.Base
