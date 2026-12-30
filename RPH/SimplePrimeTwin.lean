module

public import RPH.SimplePrimeCover
public import RPH.SimplePrimeGlobal
public import RPH.ModelHeightPoleRefine
public import RPH.LogFinite

@[expose] public section

/-! Local equations for the two reduced boundaries in the same affine charts. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.ModelHeight.Fibre RPH.Projection RPH.Laurent RPH.LogForm
open RPH.DivisorOrder RPH.Series
open scoped Classical
open RPH.ModelHeight.Cover
namespace RPH.SimplePrime
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper Family.ft
variable {K E Ω α : Type} [Field K] [NumberField K] [Field E] [Field Ω] [Fintype α]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    [Algebra K E] [Algebra E Ω] [Algebra K Ω]
    (M : Arithmetic V.π) (F : ModelHeight.Family (V.i ≫ M.j) V.ι)
    (L : ∀ y, LocalData V y) (σ : V.X.functionField ≃+* Ω)

    (Y : Extra V)

structure Twin where
  W : PoleChart M F L σ
  δ : Γ(V.X,W.U)
  hd : ∀ z (h : z ∈ W.U), idealAt Y.D z = Ideal.span {V.X.presheaf.germ W.U z h δ}

attribute [local instance] PoleChart.inhabited

variable (setup : Setup) (hσ : Compatible V σ) (hL : Coherent L)
include setup hσ hL

theorem twin_at (y : V.X) : ∃ W : Twin M F L σ Y, y ∈ W.W.U := by
  obtain ⟨U,hy,e,he⟩ := hL y
  obtain ⟨D,hd,δ,hD⟩ := boundary_frame V setup y
  have H := (setup.variety V.π).log V.sm
  obtain ⟨T,ht,d,_,hd'⟩ := (H.divisor Y.D (H.snc Y.D Y.snc)).2.1 y
  obtain ⟨A,ha,j,hA⟩ := V.choose_frame M F setup y
  obtain ⟨W,hw,h,hsub⟩ := exists_isAffineOpen_mem_and_subset (X := V.X)
    (x := y) (U := U ⊓ D ⊓ (A ⊓ T.1)) ⟨⟨hy,hd⟩,ha,ht⟩
  let t : W ⟶ T.1 := homOfLE (hsub.trans (inf_le_right.trans inf_le_right))
  let i : W ⟶ D := homOfLE (hsub.trans (inf_le_left.trans inf_le_right))
  have : Nonempty W := ⟨⟨y,h⟩⟩
  obtain ⟨B⟩ := V.coefficients M F W (inField σ W) setup (field_mem W)
    (RingHom.ext (hσ W _)) j (fun z hz => hA z (hsub hz).2.1)
  refine ⟨⟨⟨W,hw,e,V.X.presheaf.map i.op δ,fun z hz => he z (hsub hz).1.1,?_,B⟩,
    V.X.presheaf.map t.op d,?_⟩,h⟩
  · intro z hz
    rw [V.X.presheaf.germ_res_apply]
    exact hD _ _
  · intro z hz
    rw [V.X.presheaf.germ_res_apply,ideal_on_affine Y.D T (t.le hz),hd',Ideal.map_span,
      Set.image_singleton]

theorem twin_charts :
    ∃ T : Finset (Twin M F L σ Y), ∀ y : V.X, ∃ W ∈ T, y ∈ W.W.U := by
  have := QuasiCompact.compactSpace_of_compactSpace V.π
  let u := fun W : Twin M F L σ Y => (W.W.U : Set V.X)
  have hc : Set.univ ⊆ ⋃ W, u W := fun y _ =>
    Set.mem_iUnion.mpr (twin_at M F L σ Y setup hσ hL y)
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover u (fun W => W.W.U.isOpen) hc
  refine ⟨T,fun y => ?_⟩
  obtain ⟨W,hw⟩ := Set.mem_iUnion.mp (hT (Set.mem_univ y))
  obtain ⟨hW,h⟩ := Set.mem_iUnion.mp hw
  exact ⟨W,hW,h⟩

omit setup hσ hL
variable {M F L σ Y}

theorem pole_in_boundary (T : Twin M F L σ Y) (setup : Setup) (hσ : Compatible V σ)
    (r : Ideal Γ(V.X,T.W.U)) (hr : r.IsPrime) :
    let _ := (inField σ T.W.U).toAlgebra
    ¬ LocalFraction r η → T.δ ∈ r := by
  intro _ h
  let z : Spec Γ(V.X,T.W.U) := ⟨r,hr⟩
  let y := T.W.affine.isoSpec.inv z
  have hy : T.W.affine.primeIdealOf y = z := by
    change T.W.affine.isoSpec.hom (T.W.affine.isoSpec.inv z) = _
    rw [← Scheme.Hom.comp_apply,Iso.inv_hom_id]
    rfl
  suffices hh : V.X.presheaf.germ T.W.U y.val y.property T.δ ∈
      IsLocalRing.maximalIdeal (O y.val) by
    have hp := stalk_prime T.W.affine y T.δ hh
    rw [hy] at hp
    exact hp
  by_contra hn
  have hd : y.val ∉ Y.D.support := by
    apply ((setup.line V.X).ideal Y.D).1 y.val |>.mpr
    rw [T.hd _ y.property,Ideal.span_singleton_eq_top]
    exact IsLocalRing.notMem_maximalIdeal.mp hn
  have hc : y.val ∈ commonOpen (fun i => Option.elim i Y.q V.q)
      (fun _ => RPH.ProjectiveLine.chart) := by
    by_contra hh
    exact hd (show y.val ∈ (Y.D.support : Set V.X) by rw [Y.boundary]; exact hh)
  obtain ⟨a,ha⟩ := finite_coordinate σ hσ _ _ Y.hq y.val (by
    rw [RPH.ProjectiveLine.openZero,← RPH.ProjectiveLine.chart_range]
    exact hc none)
  have hf := stalk_fraction σ T.W.affine y a
  rw [ha,V.pole,hy] at hf
  exact h hf

end RPH.SimplePrime
