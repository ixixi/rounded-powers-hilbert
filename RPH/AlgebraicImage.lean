module

public import RPH.TorusImage
public import RPH.Descent
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.Polynomial.IntegralNormalization

@[expose] public section


/-! Thinness of the image of a torus map with a nontrivial algebraic
function over its field of values. The base field need not be closed. -/

noncomputable section
open scoped Classical nonZeroDivisors
open Polynomial
namespace RPH.Image
variable {k d s : ℕ} {K L : Type} [Field K] [Field L]

theorem nontrivial_poly [Algebra K L] {x : L} (hx : IsAlgebraic K x)
    (hn : x ∉ (algebraMap K L).range) :
    ∃ P : K[X], Irreducible P ∧ 2 ≤ P.natDegree ∧ P.eval₂ (algebraMap K L) x = 0 := by
  refine ⟨minpoly K x, minpoly.irreducible hx.isIntegral, ?_, minpoly.aeval _ _⟩
  have h₁ := minpoly.natDegree_pos hx.isIntegral
  have h₂ := mt minpoly.natDegree_eq_one_iff.mp hn
  omega

theorem transport {T : Type} [Field T] [Algebra T L] (e : Functions d K ≃+* T)
    {x : L} {P : T[X]} (hm : Irreducible P) (hd : 2 ≤ P.natDegree)
    (hx : P.eval₂ (algebraMap T L) x = 0) :
    ∃ F : Family d K, Irreducible (generic F) ∧ 2 ≤ F.natDegree ∧
      F.eval₂ (((algebraMap T L).comp e.toRingHom).comp (algebraMap (Params d K) (Functions d K))) x = 0 := by
  let Q := P.map e.symm.toRingHom
  have hi : Irreducible Q := by
    rw [show Q = mapEquiv e.symm P from rfl, MulEquiv.irreducible_iff]
    exact hm
  have hd' : 2 ≤ Q.natDegree := by
    rw [show Q = P.map e.symm.toRingHom from rfl, natDegree_map_eq_of_injective e.symm.injective]
    exact hd
  have hv : Q.eval₂ ((algebraMap T L).comp e.toRingHom) x = 0 := by
    rw [show Q = P.map e.symm.toRingHom from rfl, eval₂_map, RingHom.comp_assoc,
      show e.toRingHom.comp e.symm.toRingHom = RingHom.id T from RingHom.ext e.apply_symm_apply,
      RingHom.comp_id]
    exact hx
  obtain ⟨hf, he⟩ := Descent.denominator hi hd'
  exact ⟨_, hf, he, IsLocalization.integerNormalization_eval₂_eq_zero (Params d K)⁰ _ _ hv⟩

theorem equation {Y : Fin d → L} [Algebra K L]
    (hy : AlgebraicIndependent K Y) {x : L}
    (hx : IsAlgebraic (IntermediateField.adjoin K (Set.range Y)) x)
    (hn : x ∉ IntermediateField.adjoin K (Set.range Y)) :
    ∃ F : Family d K, Irreducible (generic F) ∧ 2 ≤ F.natDegree ∧
      F.eval₂ (MvPolynomial.aeval Y).toRingHom x = 0 := by
  let T := IntermediateField.adjoin K (Set.range Y)
  have hc : x ∉ (algebraMap T L).range := by
    rintro ⟨a, ha⟩
    apply hn
    rw [← ha]
    exact a.property
  obtain ⟨P,hp,hd,he⟩ := nontrivial_poly hx hc
  let e : Functions d K ≃+* T := hy.aevalEquivField.toRingEquiv
  have ha : ((algebraMap T L).comp e.toRingHom).comp (algebraMap (Params d K) (Functions d K)) =
      (MvPolynomial.aeval Y).toRingHom := RingHom.ext fun p =>
    hy.aevalEquivField_algebraMap_apply_coe p
  rw [← ha]
  exact transport e hp hd he

theorem specialize_cover {R A : Type} [CommRing R] [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Algebra A L] [IsFractionRing A L]
    (f : R →+* A) (g : A →+* K) {P : R[X]} (hd : 2 ≤ P.natDegree)
    {x : L} (hx : P.eval₂ ((algebraMap A L).comp f) x = 0) :
    (g.comp f) P.leadingCoeff = 0 ∨ ∃ y : K, P.eval₂ (g.comp f) y = 0 := by
  by_cases hl : (g.comp f) P.leadingCoeff = 0
  · exact .inl hl
  right
  have hp : P ≠ 0 := fun h => hl (by rw [h, leadingCoeff_zero, map_zero])
  have h₁ : 1 ≤ P.natDegree := by omega
  let a := (algebraMap A L).comp f
  have he : P.integralNormalization.eval₂ a (a P.leadingCoeff * x) = 0 := by
    rw [integralNormalization_eval₂_leadingCoeff_mul h₁, hx, mul_zero]
  have hi : IsIntegral A (a P.leadingCoeff * x) := by
    refine ⟨P.integralNormalization.map f, (monic_integralNormalization hp).map f, ?_⟩
    rw [eval₂_map]
    exact he
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have h₀ : P.integralNormalization.eval₂ f b = 0 := by
    apply IsFractionRing.injective A L
    rw [hom_eval₂, hb, map_zero]
    exact he
  let y := g b / (g.comp f) P.leadingCoeff
  have hy : (g.comp f) P.leadingCoeff * y = g b := mul_div_cancel₀ _ hl
  have ha := congrArg g h₀
  rw [hom_eval₂, ← hy, integralNormalization_eval₂_leadingCoeff_mul h₁, map_zero] at ha
  exact ⟨y, (mul_eq_zero.mp ha).resolve_left (pow_ne_zero _ hl)⟩


theorem rational_cover {T : Set (Fin k → ℤ)} (u : Params d K →+* Params k K)
    (r : Params k K →+* Params d K) (hr : r.comp u = RingHom.id _)
    {F : Family d K} (hf : Irreducible (generic F)) (hd : 2 ≤ F.natDegree)
    (hT : ∀ z ∈ T, let e := (MvPolynomial.eval (fun j => (z j : K))).comp u
                   e F.leadingCoeff = 0 ∨ ∃ y : K, F.eval₂ e y = 0) :
    PolyThin K T := by
  have hu : Function.Injective u :=
    Function.LeftInverse.injective (g := r) (fun y => DFunLike.congr_fun hr y)
  have hne : u F.leadingCoeff ≠ 0 := by
    rw [map_ne_zero_iff _ hu, leadingCoeff_ne_zero]
    intro he
    rw [he, natDegree_zero] at hd
    omega
  have hi := Linear.generic_pullback u r hr F hf
  have hd' : 2 ≤ (F.map u).natDegree := by rwa [natDegree_map_eq_of_injective hu]
  apply PolyThin.subset (.union (.closed _ hne) (.cover _ hi hd'))
  intro z hz
  rcases hT z hz with h|⟨y,hy⟩
  · exact .inl h
  · right
    refine ⟨y, ?_⟩
    rw [specialize, map_map, IsRoot.def, eval_map]
    exact hy

theorem thin_algebraic {T : Set (Fin k → ℤ)} (u : Params d K →+* Params k K)
    (r : Params k K →+* Params d K) (hr : r.comp u = RingHom.id _)
    (Y : Fin d → functionsAtTorus s K)
    (hT : ∀ z ∈ T, ∃ t : Fin s → Kˣ,
      (MvPolynomial.eval (fun j => (z j : K))).comp u =
      MvPolynomial.eval (fun i => torusEval t (Y i)))
    (hy : AlgebraicIndependent K (fun i => (Y i).val))
    {x : Functions s K}
    (hx : IsAlgebraic (IntermediateField.adjoin K (Set.range fun i => (Y i).val)) x)
    (hn : x ∉ IntermediateField.adjoin K (Set.range fun i => (Y i).val)) : PolyThin K T := by
  obtain ⟨F, hf, hd, he⟩ := equation hy hx hn
  let : NormalizedGCDMonoid (Params s K) := Classical.arbitrary _
  have : IsIntegrallyClosed (functionsAtTorus s K) :=
    isIntegrallyClosed_of_isLocalization _ (denom s K) (denom_le s K)
  let a := MvPolynomial.eval₂Hom
    ((algebraMap (Params s K) (functionsAtTorus s K)).comp MvPolynomial.C) Y
  have hv : (algebraMap (functionsAtTorus s K) (Functions s K)).comp a =
      (MvPolynomial.aeval (fun i => (Y i).val) : Params d K →ₐ[K] _).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [a, RingHom.comp_apply, MvPolynomial.eval₂Hom_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_C]
      rfl
    · intro i
      simp only [a, RingHom.comp_apply, MvPolynomial.eval₂Hom_X',
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_X]
      rfl
  rw [← hv] at he
  apply rational_cover u r hr hf hd
  intro z hz
  obtain ⟨t, ht⟩ := hT z hz
  have ha : (torusEval t).comp a = MvPolynomial.eval (fun i => torusEval t (Y i)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [a, torusEval_map]
    · intro i
      simp [a]
  rw [ht, ← ha]
  exact specialize_cover a (torusEval t) hd he


variable [NumberField K] {a : Fin k → ℝ} (f : Frame a K)
    (π : (Fin k → K) →ₗ[K] (Fin d → K)) (c N : ℕ)

/-- Base change of the Laurent tuple to an arbitrary extension of the coefficients. -/
def overField (ι : K →+* L) (i : Fin d) : Functions f.s L := (coordinates f π c N ι i).val

theorem dominant (hπ : Function.Surjective π) (ι : K →+* L)
    (hy : AlgebraicIndependent L (overField f π c N ι))
    {x : Functions f.s L}
    (hx : IsAlgebraic (IntermediateField.adjoin L (Set.range (overField f π c N ι))) x)
    (hn : x ∉ IntermediateField.adjoin L (Set.range (overField f π c N ι)))
    (b : Fin d → K) : PolyThin L (f.imageSet π c N b) := by
  obtain ⟨u,r,hr,he⟩ := section_project ι π hπ b
  apply thin_algebraic u r hr (coordinates f π c N ι) _ hy hx hn
  rintro z ⟨t, ht⟩
  refine ⟨torusPoint ι t, ?_⟩
  rw [he, ht]
  simp only [Pi.add_apply, add_sub_cancel_left, coordinates_special]

/-- The remaining geometric descent only concerns the field of constants.
No height, specialization or thin-set condition occurs here. -/
def Descends : Prop :=
  AlgebraicIndependent ℂ (f.pullback π c N) → ¬ RegularMap (f.pullback π c N) →
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (ι : K →+* E),
      AlgebraicIndependent E (overField f π c N ι) ∧
      ∃ x : Functions f.s E,
        IsAlgebraic (IntermediateField.adjoin E (Set.range (overField f π c N ι))) x ∧
        x ∉ IntermediateField.adjoin E (Set.range (overField f π c N ι))

theorem image_thin
    (hbase : ∀ c < f.M, ∀ (d : ℕ) (π : (Fin k → K) →ₗ[K] (Fin d → K)),
      Function.Surjective π → Frame.RationalProjection π → LinearMap.ker π = f.W c →
      ∀ N : ℕ, 1 ≤ N → Descends f π c N) :
    f.ImageThin := by
  intro c hc d π hπ hq hw N hN hbad b
  by_cases h : AlgebraicIndependent ℂ (f.pullback π c N)
  · obtain ⟨E,_,_,ι,hy,x,hx,hn⟩ := hbase c hc d π hπ hq hw N hN h hbad
    exact ⟨E,inferInstance,inferInstance,dominant f π c N hπ ι hy hx hn b⟩
  · exact ⟨ℚ,inferInstance,inferInstance,nondominant f π c N hπ h b⟩

end RPH.Image
