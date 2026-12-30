module

public import RPH.ModelHeightSmooth
public import RPH.ModelHeightFields
public import RPH.ProjectiveEmbedding

@[expose] public section


/-! Construct the smooth model for the actual finite covering field. The
simultaneous graph includes every archimedean translate. At finite places
the translation is identically zero. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Projection RPH.GenericLaurent RPH.Laurent RPH.Series
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] RPH.ProjectiveLine.proper RPH.ProjectiveLine.chart_open

local notation "P₁" => RPH.ProjectiveLine.line
local notation "j₀" => RPH.ProjectiveLine.chart

variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} (f : LocalFrame a K) (P : Split (f.W c) p l)
    [Algebra (RingOf E f.s l) Ω]
local notation "R₀" => RingOf E f.s l
local notation "κ₀" => RingHom.comp (algebraMap R₀ Ω) (algebraMap E R₀)

structure Cover (ρ : K →+* E) (η : Ω) where
  R : Type
  [ring : CommRing R]
  [alg : Algebra K R]
  [ft : Algebra.FiniteType K R]
  [dom : IsDomain R]
  X : Scheme.{0}
  π : X ⟶ sp K
  [sm : Smooth π]
  [proper : IsProper π]
  [integral : AlgebraicGeometry.IsIntegral X]
  proj : OAI.NumberTheory.Vojta.Projective π
  i : sp R ⟶ X
  [op : IsOpenImmersion i]
  hi : i ≫ π = spMap (algebraMap K R)
  ι : R →+* Ω
  inj : Function.Injective ι
  field : ∀ y : Ω, ∃ a b : R, ι b ≠ 0 ∧ ι a / ι b = y
  hc : ∀ a, ι (algebraMap K R a) = κ₀ (ρ a)
  u : Index f.s l → R
  tor : (Fin f.s → ℤ) → R
  hu : ∀ j, ι (u j) = algebraMap R₀ Ω (monomial E f.s l j)
  ht : ∀ b ∈ f.support, ι (tor b) = algebraMap R₀ Ω (torusMon E l b)
  ξ : R
  pole : ι ξ = η
  q : Index f.s l → (X ⟶ P₁)
  hq : ∀ b, i ≫ q b = atValue (u b) ≫ j₀
  extra : ∀ (v : RPH.Place K) (j : Fin l), ∃ t : X ⟶ P₁,
    i ≫ t = atValue (translated f P u tor v j) ≫ j₀
  D : X.IdealSheafData
  snc : HasSimpleNormalCrossings D
  boundary : (D.support : Set X) = (commonOpen q (fun _ => j₀))ᶜ

theorem translate_map {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (g : A →ₐ[K] B) (u : Index f.s l → A) (tor : (Fin f.s → ℤ) → A)
    (v : RPH.Place K) (j : Fin l) :
    translated f P (g ∘ u) (g ∘ tor) v j = g (translated f P u tor v j) := by
  simp only [translated,map_sub,map_sum,map_mul,AlgHom.commutes,Function.comp_apply]

/-- Additional prescribed rational functions extending to the projective line. -/
def Cover.extendsOn {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω}
    (V : Cover f P ρ η) (W : Finset Ω) : Prop :=
  let _ := V.ring
  ∀ w ∈ W, ∃ (y : V.R) (q : V.X ⟶ P₁), V.ι y = w ∧ V.i ≫ q = atValue y ≫ j₀

variable [Algebra (TorusField E f.s l) Ω]
    [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω]

set_option maxHeartbeats 800000 in
theorem cover_extra (setup : Setup) (ρ : K →+* E) (hρ : FiniteParameters ρ) (η : Ω)
    (W : Finset Ω) : ∃ V : Cover f P ρ η, V.extendsOn W := by
  let _ := (RingHom.comp κ₀ ρ).toAlgebra
  obtain ⟨A,hA,hF,u,tor,ξ,hu,ht,hξ,hW⟩ :=
    covering_model (l := l) ρ hρ η f.support W
  let v : ((K ≃ₐ[ℚ] K) × Fin l) → A :=
    fun w => translated f P u tor (.inl w.1) w.2
  let extra (w : ↥W) : A := ⟨w.val,hW _ w.property⟩
  have him : Immersions K := fun R _ _ _ => RPH.ProjectiveLine.embedding K R
  obtain ⟨X,π,a,ha,i,q,D,hX,hsm,hpr,hp,hi,hπ,hD,hd,hq,hv⟩ :=
    smooth_model (J := Fin 2) setup him u (Sum.elim v extra) j₀
  let R := Localization.Away a
  have : IsDomain R := Localization.Away.isDomain ha
  let g : A →ₐ[K] R := IsScalarTower.toAlgHom K A R
  obtain ⟨ι,hι,hι'⟩ := localize_embedding (algebraMap A Ω) (IsFractionRing.injective A Ω) a ha
  have h (z : A) : ι (g z) = z := hι' _
  have hextra (w) (hw : w ∈ W) :
      ∃ (y : R) (t : X ⟶ P₁), ι y = w ∧ i ≫ t = atValue y ≫ j₀ := by
    obtain ⟨t,hv'⟩ := hv (.inr ⟨w,hw⟩)
    exact ⟨g (extra ⟨w,hw⟩),t,h _,hv'⟩
  refine ⟨{
    R := R, X := X, π := π, proj := hp, i := i, hi := hπ, ι := ι, inj := hι,
    field := ?_, hc := ?_, u := g ∘ u, tor := g ∘ tor, hu := ?_, ht := ?_,
    ξ := g ξ, pole := (h ξ).trans hξ, q := q, hq := hq, extra := ?_, D := D, snc := hD,
    boundary := hd },hextra⟩
  · intro y
    obtain ⟨r,s,hs,hy⟩ := IsFractionRing.div_surjective A y
    refine ⟨g r,g s,?_,?_⟩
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
      refine ⟨q (.inr j),?_⟩
      simp [translated,LocalFrame.coeff]
      exact hq (.inr j)

theorem cover (setup : Setup) (ρ : K →+* E) (hρ : FiniteParameters ρ) (η : Ω) :
    Nonempty (Cover f P ρ η) :=
  (cover_extra f P setup ρ hρ η ∅).nonempty

end RPH.ModelHeight
