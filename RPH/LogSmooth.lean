module

public import RPH.LogFactors

@[expose] public section


/-! The actual SNC stalks are regular. The relative differentials
are free, with rank computed in the common fraction field. -/
noncomputable section
open Module IsLocalRing NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.Projection RPH.ModelHeight RPH.Laurent
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} (V : Cover f P ρ η)

theorem regular_stalk (h : RegularFactorial) (y : V.X) :
    IsRegularLocalRing (O y) ∧ ∃ (m : ℕ) (d : Fin m → O y),
      (∀ i, Prime (d i)) ∧ idealAt V.D y = Ideal.span {∏ i, d i} := by
  have := LocallyOfFiniteType.isLocallyNoetherian V.π
  exact crossing_parameters h (V.snc y)

theorem normal_open (h : RegularFactorial) (U : V.X.Opens) (ha : IsAffineOpen U)
    (hU : Nonempty U) : IsIntegrallyClosed Γ(V.X,U) := by
  let (x : PrimeSpectrum Γ(V.X,U)) : Algebra Γ(V.X,U) (O (ha.fromSpec x)) :=
    TopCat.Presheaf.algebra_section_stalk V.X.presheaf _
  have (P : Ideal Γ(V.X,U)) [hp : P.IsPrime] :
      IsLocalization.AtPrime (O (ha.fromSpec ⟨P,hp⟩)) P :=
    ha.isLocalization_stalk' ⟨P,hp⟩ (ha.isoSpec.inv _).2
  apply IsIntegrallyClosed.of_isLocalization_maximal
    (fun P hP => O (ha.fromSpec ⟨P,hP.isPrime⟩))
  intro P hP
  have := (regular_stalk V h (ha.fromSpec ⟨P,hP.isPrime⟩)).1
  have := h (O (ha.fromSpec ⟨P,hP.isPrime⟩))
  infer_instance

def stalkConstants (y : V.X) : K →+* O y :=
  (V.X.presheaf.germ ⊤ y trivial).hom.comp
    (V.π.appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom)

theorem stalk_constants_eq (U : V.X.Opens) {y : V.X} (hy : y ∈ U) (c : K) :
    stalkConstants V y c = V.X.presheaf.germ U y hy (constants V U c) := by
  unfold stalkConstants constants
  simp only [RingHom.comp_apply]
  exact (V.X.presheaf.germ_res_apply (homOfLE (le_top : U ≤ ⊤)) y hy _).symm

theorem smooth_stalk (y : V.X) :
    let _ := (stalkConstants V y).toAlgebra
    Algebra.FormallySmooth K (O y) ∧ Algebra.EssFiniteType K (O y) := by
  let _ := (stalkConstants V y).toAlgebra
  obtain ⟨U,ha,hy,_⟩ := exists_isAffineOpen_mem_and_subset (X := V.X)
    (x := y) (U := ⊤) trivial
  let _ := (constants V U).toAlgebra
  let _ := V.X.presheaf.algebra_section_stalk (⟨y,hy⟩ : U)
  have : IsScalarTower K Γ(V.X,U) (O y) := .of_algebraMap_eq (stalk_constants_eq V U hy)
  let e := (Scheme.ΓSpecIso (.of K)).inv
  have he : e.hom.Smooth := RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso e)
  have hg := V.π.smooth_appLE (isAffineOpen_top _) ha (by simp)
  have : Algebra.Smooth K Γ(V.X,U) := RingHom.smooth_algebraMap.mp (he.comp hg)
  have := ha.isLocalization_stalk ⟨y,hy⟩
  let p := (ha.primeIdealOf ⟨y,hy⟩).asIdeal
  have := Algebra.EssFiniteType.of_isLocalization (O y) p.primeCompl
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := O y) p.primeCompl
  exact ⟨Algebra.FormallySmooth.comp K Γ(V.X,U) _,Algebra.EssFiniteType.comp K Γ(V.X,U) _⟩

theorem free_stalk (y : V.X) :
    let _ := (stalkConstants V y).toAlgebra
    Module.Free (O y) (KaehlerDifferential K (O y)) := by
  let _ := (stalkConstants V y).toAlgebra
  obtain ⟨hs,hf⟩ := smooth_stalk V y
  exact Module.free_of_flat_of_isLocalRing

end RPH.LogForm
