module

public import RPH.ModelHeightPoleChart

@[expose] public section


/-! A rational equation in the covering field specializes at every
chart point on which its two regular coefficients are defined. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.ModelHeight.Fibre RPH.Projection RPH.Laurent RPH.LogForm
open RPH.DivisorOrder RPH.Series
open scoped Classical
namespace RPH.ModelHeight.Cover
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper Family.ft
variable {K E Ω α : Type} [Field K] [NumberField K] [Field E] [Field Ω] [Fintype α]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}

theorem chart_value (V : Cover f P ρ η) (a : V.R) :
    ∃ (U : V.X.Opens) (t : Γ(V.X,U)) (hi : ∀ x, V.i x ∈ U),
      ∀ (D : Type) [Field D] (g : V.R →+* D),
        scalar (evalAt (spMap g ≫ V.i)) U (hi _) t = g a := by
  let U := V.i ''ᵁ ⊤
  let t := (V.i.appIso ⊤).inv ((Scheme.ΓSpecIso (.of V.R)).inv a)
  have hi (x) : V.i x ∈ U := ⟨x,trivial,rfl⟩
  have ht : restrictToAffine V.i hi t = a := by
    unfold restrictToAffine U
    rw [← V.i.appIso_hom']
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (show (Scheme.ΓSpecIso (.of V.R)).inv ≫ (V.i.appIso ⊤).inv ≫
        (V.i.appIso ⊤).hom ≫ (Scheme.ΓSpecIso (.of V.R)).hom = 𝟙 _ by simp)) a
  refine ⟨U,t,hi,fun D _ g => ?_⟩
  exact (restrictToAffine_eval V.i hi g t).trans (congrArg g ht)

theorem eval_product (V : Cover f P ρ η) (σ : V.X.functionField ≃+* Ω)
    (hσ : Compatible V σ) (U : V.X.Opens) [Nonempty U] (q z : Γ(V.X,U))
    (hq : inField σ U q = η * inField σ U z)
    (y : V.R →ₐ[K] K) (hy : supp (chartPoint V.i V.hi y).val ∈ U) :
    let φ := scalar (evalAt (chartPoint V.i V.hi y).val) U hy
    φ q = y V.ξ * φ z := by
  obtain ⟨W,t,hi,ht⟩ := V.chart_value V.ξ
  have : Nonempty W := ⟨⟨_,hi (supp (spMap V.ι))⟩⟩
  have hw : inField σ W t = η :=
    (hσ W (hi (supp (spMap V.ι))) t).trans ((ht Ω V.ι).trans V.pole)
  let g := (algebraMap K K).comp y.toRingHom
  let p := chartPoint V.i V.hi y
  let x := supp p.val
  have hx : x ∈ W := hi (supp (spMap g))
  have he : V.X.presheaf.germ U x hy q =
      V.X.presheaf.germ W x hx t * V.X.presheaf.germ U x hy z := by
    let _ := (fromStalk σ x).toAlgebra
    have := fraction_stalk σ x
    apply IsFractionRing.injective (O x) Ω
    change fromStalk σ x _ = fromStalk σ x _
    rw [map_mul,fromStalk_germ,fromStalk_germ,fromStalk_germ,hq,hw]
  change evalAt p.val (V.X.presheaf.germ U x hy q) =
    g V.ξ * evalAt p.val (V.X.presheaf.germ U x hy z)
  rw [he,map_mul]
  exact congrArg (· * _) (ht K g)

end RPH.ModelHeight.Cover
