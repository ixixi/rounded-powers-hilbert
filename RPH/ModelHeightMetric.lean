module

public import RPH.ModelHeightSpread

@[expose] public section


/-! Use the original arithmetic setup to compute both heights on K itself.
The counting model may be chosen separately from the integral line models. -/
noncomputable section
open Filter CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open OAI.NumberTheory.Vojta RPH.VojtaUse RPH.Projection
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] FieldOfDefinition.num
variable {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra K R]
    {X T : Scheme.{0}} {π : X ⟶ sp K}

/-- A choice of integral model, stalk coordinates and metric at infinity. -/
structure Metric (π : X ⟶ sp K) (L : X.Modules) where
  m : OAI.NumberTheory.Vojta.Model π L
  b : StalkCoordinates L
  H : Hermitian π b

def Metric.height {L : X.Modules} (d : Metric π L) (x : Pt π K) : ℝ :=
  formula d.m d.b d.H x 1

omit [NumberField K] in
theorem support_eq (i : sp R ⟶ X) (hi : i ≫ π = spMap (algebraMap K R))
    (x : R →ₐ[K] K) (F : Type) [Field F] [Algebra K F] :
    supp (point i hi x F).val = supp (point i hi x K).val := by
  have e : (point i hi x F).val =
      spMap (algebraMap K F) ≫ (point i hi x K).val := by
    simp only [point,Model.atPoint,spMap,← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp]
  rw [e]
  exact congrArg (fun y => (point i hi x K).val y) (Subsingleton.elim _ _)

variable [AlgebraicGeometry.IsIntegral X] [IsProper π] (setup : Setup)

include setup in
theorem metrics (L : X.Modules) (hl : IsLine L) : Nonempty (Metric π L) := by
  have w := (setup.arithmetic π).weil L hl
  obtain ⟨m,_,_⟩ := w.model
  obtain ⟨b⟩ := (setup.line X).coords L hl
  obtain ⟨H⟩ := w.hermitian b
  exact ⟨m,b,H⟩

include setup in
theorem exact_height {L : X.Modules} (hl : IsLine L) (d : Metric π L) :
    ∃ h : AlgPt π → ℝ, Weil L h ∧ ∀ (i : sp R ⟶ X) (hi : i ≫ π = spMap (algebraMap K R))
      (x : R →ₐ[K] K), h (point i hi x (AlgebraicClosure K)) = d.height (point i hi x K) := by
  have ar := setup.arithmetic π
  obtain ⟨g,hg⟩ := (ar.weil L hl).exactHeight d.m d.b d.H
  refine ⟨fun x => g (supp x.val),⟨d.m,d.b,d.H,0,?_⟩,?_⟩
  · intro x P
    simp [hg P.desc 1 one_ne_zero,ar.supp_desc x P]
  · intro i hi x
    rw [Metric.height,hg _ _ one_ne_zero]
    exact congrArg g (support_eq i hi x (AlgebraicClosure K))

include setup in
theorem spread {I : Type} [Finite I] [IsProper (terminal.from T)]
    (S : Finset (FinitePlace K)) (a : I → (X ⟶ T)) :
    ∃ (N : CountingModel π) (q : I → (N.Y ⟶ T)),
      places N = S ∧ ∀ k, N.j ≫ q k = a k := by
  obtain ⟨M,hM,_,_⟩ := (setup.arithmetic π).model (S.image FinitePlace.maximalIdeal)
  obtain ⟨N,q,hN,hq⟩ := extend_model M a
  refine ⟨N,q,?_,hq⟩
  rw [places,hN,hM,Finset.image_image]
  simp [Function.comp_def]

variable {k p l c : ℕ} {a : ℕ → Fin k → ℝ} (f : LocalFrame a K) (P : Split (f.W c) p l)
    (z : ℕ → Fin k → ℤ) (m : ℕ → ℕ)
    (i : sp R ⟶ X) (hi : i ≫ π = spMap (algebraMap K R))
    (u : Index f.s l → R) (x : ℕ → R →ₐ[K] K)
    [IsProper (terminal.from T)] (a₀ : Index f.s l → (X ⟶ T))
    (j : Index f.s l → (sp (Polynomial ℤ) ⟶ T))
    [∀ b, IsOpenImmersion (j b)]
    (ha : ∀ b, i ≫ a₀ b = atValue (u b) ≫ j b)
    (hx : ∀ᶠ n in atTop, ∀ b, x n (u b) = value f P z m n b)

include setup ha hx in
theorem choose_model (S : Finset (FinitePlace K)) (hs : Weighted.Admissible f S) :
    ∃ (M : CountingModel π) (U : Set M.Y), places M = S ∧ IsOpen U ∧
      Disjoint U (M.j '' (commonOpen a₀ j)ᶜ) ∧ interior i hi M x U ∧
      ∀ᶠ n in atTop, count M (commonOpen a₀ j)ᶜ (definitionField i hi (x n)).desc = 0 := by
  have : T.IsSeparated := ⟨inferInstance⟩
  obtain ⟨M,q,hM,hq⟩ := spread (π := π) setup S a₀
  have he (b) : i ≫ M.j ≫ q b = atValue (u b) ≫ j b := by rw [hq,ha]
  have hb : boundary M f q j = (commonOpen a₀ j)ᶜ := by
    ext y
    change (¬ ∀ b, q b (M.j y) ∈ Set.range (j b)) ↔ ¬ ∀ b, a₀ b y ∈ Set.range (j b)
    simp_rw [← hq]
    rfl
  have hs' : Weighted.Admissible f (places M) := hM.symm ▸ hs
  rw [← hb]
  exact ⟨M, commonOpen q j, hM, open_common q j, boundary_disjoint M f q j,
    inside_field M f P z m i hi u x q j hs' he hx,
    zero_count M f P z m i hi u x q j hs' he hx⟩

variable [IsDomain R] [IsOpenImmersion i] [Smooth π]

/- The truncated inequality evaluated on K, with the same fixed choice of
integral models and Hermitian metrics for every positive epsilon. -/
include setup ha hx in
theorem bound (S : Finset (FinitePlace K)) (hs : Weighted.Admissible f S)
    (theoremA : Truncated) (D : X.IdealSheafData)
    (hD : HasSimpleNormalCrossings D) (hd : (D.support : Set X) = (commonOpen a₀ j)ᶜ)
    (A : X.Modules) (hL : IsLine A) (hB : Big π A)
    (d : Metric π (logCanonicalBundle π D)) (e : Metric π A)
    (hn : ∀ r, r ≠ 0 → ∀ᶠ n in atTop, x n r ≠ 0) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ n in atTop,
      d.height (point i hi (x n) K) ≤ ε * e.height (point i hi (x n) K) + C := by
  have log := (setup.variety π).log inferInstance
  have hsn := log.snc D hD
  obtain ⟨g,hg,hg'⟩ := exact_height (R := R) setup (log.canonical D hsn).1 d
  obtain ⟨h,hh,hh'⟩ := exact_height (R := R) setup hL e
  obtain ⟨M,U,_,ho,hu,hint,_⟩ := choose_model setup f P z m i hi u x a₀ j ha hx S hs
  rw [← hd] at hu
  have hiq := VojtaUse.inequality i hi D A M x g h theoremA hsn hL hB hg hh hn U ho hu hint
  simpa only [hg',hh'] using hiq

end RPH.ModelHeight
