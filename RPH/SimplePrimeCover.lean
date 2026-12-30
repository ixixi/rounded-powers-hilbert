module

public import RPH.SimplePrimeBoundary
public import RPH.BaseModelCover

@[expose] public section


/-! Resolve both boundaries on the same model over the fixed parameter space. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Projection RPH.GenericLaurent RPH.Laurent RPH.Series
open scoped Classical
open RPH.ModelHeight RPH.LogForm
namespace RPH.SimplePrime
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] RPH.ProjectiveLine.proper RPH.ProjectiveLine.chart_open
attribute [local instance] Base.ring Base.alg Base.ft Base.dom Base.integral Base.op
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral Cover.op

local notation "P₁" => RPH.ProjectiveLine.line
local notation "j₀" => RPH.ProjectiveLine.chart

variable {K E Ω I : Type} [Field K] [NumberField K] [Field E] [Field Ω]

variable {k p l c : ℕ} {a : ℕ → Fin k → ℝ} (f : LocalFrame a K) (P : Split (f.W c) p l)
    [Algebra (RingOf E f.s l) Ω]
local notation "R₀" => RingOf E f.s l
local notation "κ₀" => RingHom.comp (algebraMap R₀ Ω) (algebraMap E R₀)

variable [Algebra (TorusField E f.s l) Ω]
    [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω]

structure Extra {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} (V : Cover f P ρ η) where
  q : V.X ⟶ P₁
  hq : V.i ≫ q = atValue V.ξ ≫ j₀
  D : V.X.IdealSheafData
  snc : HasSimpleNormalCrossings D
  reduced : D.radical = D
  boundary : (D.support : Set V.X) =
    (commonOpen (fun i => Option.elim i q V.q) (fun _ => j₀))ᶜ

theorem Extra.contains {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    (B : Extra V) : V.D.support ≤ B.D.support := by
  change (V.D.support : Set V.X) ⊆ B.D.support
  rw [V.boundary,B.boundary]
  exact Set.compl_subset_compl.mpr (fun _ hx i => hx (some i))

set_option maxHeartbeats 1600000 in
theorem extra_over_base (setup : Setup) (hreg : RegularFactorial) (ρ : K →+* E) (hρ : FiniteParameters ρ)
    {x : I → E} (B : Base ρ x) (η : Ω) (W : Finset Ω) :
    ∃ V : Cover f P ρ η, V.extendsOn W ∧ V.D.radical = V.D ∧ Nonempty (OverBase V B) ∧
      Nonempty (Extra V) := by
  let _ := (RingHom.comp κ₀ ρ).toAlgebra
  let φ : B.R →ₐ[K] Ω :=
    { RingHom.comp κ₀ B.ι with commutes' := fun z => congrArg κ₀ (B.hc z) }
  obtain ⟨T,hT⟩ := finite_chart_image φ
  obtain ⟨A,hA,hF,u,tor,ξ,hu,ht,hξ,hW⟩ :=
    covering_model (l := l) ρ hρ η f.support (W ∪ T)
  obtain ⟨r,hr⟩ := hT A (fun t ht => hW t (Finset.mem_union_right _ ht))
  have he : (spMap r.toRingHom ≫ B.i) ≫ B.π = spMap (algebraMap K A) := by
    rw [Category.assoc,B.hi,spMap,spMap,← Spec.map_comp,← CommRingCat.ofHom_comp]
    exact congrArg spMap (RingHom.ext (fun z => r.commutes z))
  let v : ((K ≃ₐ[ℚ] K) × Fin l) → A :=
    fun w => translated f P u tor (.inl w.1) w.2
  let extra (w : ↥W) : A := ⟨w.val,hW _ (Finset.mem_union_left _ w.property)⟩
  have him : Immersions K := fun R _ _ _ => RPH.ProjectiveLine.embedding K R
  obtain ⟨X,π,a,ha,i,q,D,b,hX,hsm,hpr,hp,hi,hπ,hb,hib,hD,hrad,hd,hq,hv⟩ :=
    smooth_model_over (J := Fin 2) setup him (fun i => Option.elim i ξ u) (Sum.elim v extra) j₀ B.π B.proj _ he
  let R := Localization.Away a
  have : IsDomain R := Localization.Away.isDomain ha
  let g : A →ₐ[K] R := IsScalarTower.toAlgHom K A R
  obtain ⟨ι,hι,hι'⟩ := localize_embedding (algebraMap A Ω) (IsFractionRing.injective A Ω) a ha
  have h (z : A) : ι (g z) = z := hι' _
  have hextra (w) (hw : w ∈ W) :
      ∃ (y : R) (t : X ⟶ P₁), ι y = w ∧ i ≫ t = atValue y ≫ j₀ := by
    obtain ⟨t,hv'⟩ := hv (.inr ⟨w,hw⟩)
    exact ⟨g (extra ⟨w,hw⟩),t,h _,hv'⟩
  have hb' : i ≫ b = spMap (g.comp r).toRingHom ≫ B.i := by
    rw [hib,← Category.assoc,restrictChart,spMap,spMap,← Spec.map_comp,← CommRingCat.ofHom_comp]
    rfl
  let q₀ := fun j => q (some j)
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have hsub : HasSimpleNormalCrossings (subboundary q₀) := by
    refine subboundary_snc _ hreg _ hD ?_
    rw [hd]
    exact Set.compl_subset_compl.mpr (fun _ hx j => hx (some j))
  have hq₀ (j) : i ≫ q₀ j = atValue (g (u j)) ≫ j₀ := hq (some j)
  have hd' : (D.support : Set X) =
      (commonOpen (fun i => Option.elim i (q none) q₀) (fun _ => j₀))ᶜ := by
    have eq : (fun i => Option.elim i (q none) q₀) = q := by funext j; cases j <;> rfl
    rw [eq,hd]
  refine ⟨{
    R := R, X := X, π := π, proj := hp, i := i, hi := hπ, ι := ι, inj := hι,
    field := ?_, hc := ?_, u := g ∘ u, tor := g ∘ tor, hu := ?_, ht := ?_,
    ξ := g ξ, pole := (h ξ).trans hξ, q := q₀, hq := hq₀, extra := ?_,
    D := subboundary q₀, snc := hsub,
    boundary := subboundary_support q₀ },hextra,subboundary_reduced q₀,⟨⟨b,hb,g.comp r,fun z => (h _).trans (hr z),hb'⟩⟩,
    ⟨q none,hq none,D,hD,hrad,hd'⟩⟩
  · intro y
    obtain ⟨r',s,hs,hy⟩ := IsFractionRing.div_surjective A y
    refine ⟨g r',g s,?_,?_⟩
    · rw [h s]
      exact (map_ne_zero_iff _ (IsFractionRing.injective A Ω)).mpr (nonZeroDivisors.ne_zero hs)
    · rw [h,h]
      exact hy
  · intro z
    rw [IsScalarTower.algebraMap_apply K A R,hι']
    rfl
  · intro j
    exact (h _).trans (hu j)
  · intro w hw
    exact (h _).trans (ht w hw)
  · intro w j
    cases w with
    | inl σ =>
      rw [translate_map]
      exact hv (.inl (σ,j))
    | inr p =>
      refine ⟨q₀ (.inr j),?_⟩
      simp [translated,LocalFrame.coeff]
      exact hq₀ (.inr j)

end RPH.SimplePrime
