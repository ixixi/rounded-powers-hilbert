module

public import RPH.RegularPull

@[expose] public section


/-! A finite test for the power pullbacks in the tuple criterion. -/
noncomputable section
open scoped Classical
open IntermediateField RPH.Coordinate RPH.Kummer Multiplicative
namespace RPH.GeometricField

theorem transport {T B L : Type} [Field T] [Field B] [Field L] [Algebra T L] [Algebra B L]
    (e : T ≃+* B) (he : ∀ t, algebraMap B L (e t) = algebraMap T L t) :
    RelClosed T L ↔ RelClosed B L := by
  have he' (b : B) : algebraMap T L (e.symm b) = algebraMap B L b := by
    rw [← he, e.apply_symm_apply]
  constructor
  · intro h x hx
    have hs : IsAlgebraic T x := hx.ringHom_of_comp_eq e.symm.toRingHom (RingHom.id L)
      e.symm.injective (RingHom.ext he')
    obtain ⟨t,rfl⟩ := h x hs
    exact ⟨e t,he t⟩
  intro h x hx
  have hs : IsAlgebraic B x := hx.ringHom_of_comp_eq e.toRingHom (RingHom.id L)
    e.injective (RingHom.ext he)
  obtain ⟨b,rfl⟩ := h x hs
  exact ⟨e.symm b,he' b⟩

theorem subfield {K A : Type} [Field K] [Field A] [Algebra K A] (B : IntermediateField K A) :
    RelClosed B A ↔ ∀ z : A, IsAlgebraic B z → z ∈ B :=
  forall_congr' fun z => imp_congr Iff.rfl (by
    constructor
    · rintro ⟨y,rfl⟩; exact y.property
    · exact fun h => ⟨⟨z,h⟩,rfl⟩)

variable {s d n : ℕ}

theorem translate (Y : Fin d → F s) (hi : AlgebraicIndependent ℂ Y)
    (φ : F s →ₐ[ℂ] F s) :
    let T := adjoin ℂ (Set.range Y)
    let _ : Algebra T (F s) := (φ.toRingHom.comp (algebraMap T (F s))).toAlgebra
    RegularMap (φ ∘ Y) ↔ RelClosed T (F s) := by
  let T := adjoin ℂ (Set.range Y)
  let B := T.map φ
  have he : adjoin ℂ (Set.range (φ ∘ Y)) = B := by
    rw [Set.range_comp]
    exact (adjoin_map _ _ _).symm
  have h₁ : RegularMap (φ ∘ Y) ↔ RelClosed B (F s) := by
    unfold RegularMap
    dsimp only
    rw [and_iff_right (hi.map' (f := φ) φ.injective),he]
    exact (subfield B).symm
  let _ : Algebra T (F s) := (φ.toRingHom.comp (algebraMap T (F s))).toAlgebra
  exact h₁.trans (transport (T.equivMap φ).toRingEquiv fun _ => rfl).symm

theorem regular_power (Y : Fin d → F s) (hi : AlgebraicIndependent ℂ Y)
    (hn : 0 < n) [IsDomain (GeometricRing (adjoin ℂ (Set.range Y)) (F s))] :
    RegularMap (upward hn ∘ Y) ↔
      integral (fibreUnits (adjoin ℂ (Set.range Y)) (unitsMap s)) n := by
  let T := adjoin ℂ (Set.range Y)
  let i := algebraMap T (F s)
  let φ := upward hn (s := s)
  let j := φ.toRingHom
  have h := translate Y hi φ
  exact h.trans (@power_iff T (F s) (F s) _ _ _ _ (j.comp i).toAlgebra j.toAlgebra
    (@IsScalarTower.of_algebraMap_eq T (F s) (F s) _ _ _ _ j.toAlgebra (j.comp i).toAlgebra
      (fun _ => rfl)) s n _ _ (unitsMap s)
    (@coord s) (power_represents s hn))

abbrev Coeffs (Y : Fin d → F s) := adjoin ℂ (Set.range Y)

abbrev GeoField (Y : Fin d → F s) [IsDomain (GeometricRing (Coeffs Y) (F s))] :=
  FractionRing (GeometricRing (Coeffs Y) (F s))

def finiteTests (Y : Fin d → F s) [IsDomain (GeometricRing (Coeffs Y) (F s))]
    (p : ℕ) : Prop :=
  ∀ u : Fin s → Fin p, (∃ i, (u i).val ≠ 0) →
     ¬ ∃ y : (GeoField Y)ˣ, Kummer.generic (GeoField Y)
        (fibreUnits (Coeffs Y) (unitsMap s)) (ofAdd (residue u)) = y^p

theorem geometry_test (Y : ℕ → Fin d → F s)
    (hp : ∀ n (hn : 0 < n), Y n = upward hn ∘ Y 1) (h : RegularMap (Y 1)) :
    ∃ (_ : IsDomain (GeometricRing (Coeffs (Y 1)) (F s))) (P : Finset ℕ),
    (∀ p ∈ P, p.Prime) ∧ (Geometric Y ↔ ∀ p ∈ P, finiteTests (Y 1) p) := by
  have hd := ((coordinate_iff _).mp h).2
  let T := Coeffs (Y 1)
  have : Algebra.EssFiniteType ℂ (F s) := by
    unfold F Functions
    infer_instance
  have : Algebra.EssFiniteType T (F s) := Algebra.EssFiniteType.of_comp ℂ T _
  obtain ⟨P,hP,ht⟩ := finite_specializations (T := T) (unitsMap s)
  refine ⟨hd,P,hP,Iff.trans ?_ ht⟩
  unfold Geometric
  apply forall_congr'
  intro n
  apply forall_congr'
  intro hn
  rw [hp n hn]
  exact regular_power _ h.1 hn

theorem pullbacks {k : ℕ} {K : Type} [Field K] [NumberField K] {a : Fin k → ℝ}
    (f : Frame a K) (π : (Fin k → K) →ₗ[K] (Fin d → K)) (c : ℕ) (hn : 0 < n) :
    f.pullback π c n = upward hn ∘ f.pullback π c 1 := by
  funext i
  simp only [Frame.pullback,Function.comp_apply,pow_one,map_sum,map_mul,AlgHom.commutes,
    map_prod,map_zpow₀]
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  exact congrArg (fun x : F f.s => x ^ u j) (upward_var hn j).symm

theorem frame_test {k : ℕ} {K : Type} [Field K] [NumberField K] {a : Fin k → ℝ}
    (f : Frame a K) (π : (Fin k → K) →ₗ[K] (Fin d → K)) (c : ℕ)
    (h : RegularMap (f.pullback π c 1)) :
    ∃ (_ : IsDomain (GeometricRing (Coeffs (f.pullback π c 1)) (F f.s))) (P : Finset ℕ),
      (∀ p ∈ P, p.Prime) ∧
        (Geometric (f.pullback π c) ↔ ∀ p ∈ P, finiteTests (f.pullback π c 1) p) :=
  geometry_test _ (fun _ => pullbacks f π c) h

end RPH.GeometricField
