module

public import RPH.Survivors
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section


/-! The character substitution associated with a spanning family of rank s
and nonzero scalars is an automorphism of the rational function field. -/
noncomputable section
open scoped Classical
open MvPolynomial IntermediateField
namespace RPH.Coordinate
open Survivors
variable {s d : ℕ}

abbrev F (s : ℕ) := Functions s ℂ

abbrev pol (p : Params s ℂ) : F s := algebraMap _ _ p

def coord (i : Fin s) : F s := pol (X i)

theorem coord_ne (i : Fin s) : coord i ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (Params s ℂ) (F s))).mpr (X_ne_zero _)

theorem coord_indep (s : ℕ) : AlgebraicIndependent ℂ (@coord s) := by
  have e : (aeval (R := ℂ) (@coord s)).toRingHom = algebraMap (Params s ℂ) (F s) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change aeval (@coord s) (C c) = pol (C c)
      rw [aeval_C]
      rfl
    · intro i
      simp [coord,pol]
  exact (show Function.Injective (aeval (R := ℂ) (@coord s)).toRingHom from
    by rw [e]; exact IsFractionRing.injective _ _)

theorem contains_all (T : IntermediateField ℂ (F s)) (h : ∀ i, coord i ∈ T)
    (x : F s) : x ∈ T := by
  have hm (p : Params s ℂ) : pol p ∈ T := by
    induction p using MvPolynomial.induction_on with
    | C c => exact T.algebraMap_mem c
    | add p q hp hq => unfold pol; rw [map_add]; exact T.add_mem hp hq
    | mul_X p i hp =>
      unfold pol
      rw [map_mul]
      exact T.mul_mem hp (h i)
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective (Params s ℂ) x
  exact T.div_mem (hm p) (hm q)

theorem map_mem (φ : F s →ₐ[ℂ] F s) (y : Fin d → F s) {x : F s}
    (h : x ∈ adjoin ℂ (Set.range y)) : φ x ∈ adjoin ℂ (Set.range (φ ∘ y)) := by
  induction h using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact subset_adjoin _ _ ⟨i,rfl⟩
  | algebraMap a => rw [φ.commutes]; exact IntermediateField.algebraMap_mem _ _
  | add x y hx hy hi hj => rw [map_add]; exact add_mem hi hj
  | inv x hx hi => rw [map_inv₀]; exact inv_mem hi
  | mul x y hx hy hi hj => rw [map_mul]; exact mul_mem hi hj

theorem map_alg (φ : F s →ₐ[ℂ] F s) (y : Fin d → F s) {x : F s}
    (h : IsAlgebraic (adjoin ℂ (Set.range y)) x) :
    IsAlgebraic (adjoin ℂ (Set.range (φ ∘ y))) (φ x) := by
  let A := adjoin ℂ (Set.range y)
  let B := adjoin ℂ (Set.range (φ ∘ y))
  let f : A →+* B := (φ.toRingHom.comp (algebraMap A _)).codRestrict B
    (fun a => map_mem φ y a.property)
  exact h.ringHom_of_comp_eq f φ.toRingHom f.injective rfl

theorem regular (φ : F s ≃ₐ[ℂ] F s) (y : Fin d → F s) (hy : RegularMap y) :
    RegularMap (φ ∘ y) := by
  refine ⟨hy.1.map' (f := φ.toAlgHom) φ.injective,?_⟩
  dsimp only
  intro z hz
  have h := map_alg φ.symm.toAlgHom _ hz
  have e : φ.symm.toAlgHom ∘ φ ∘ y = y := by funext i; simp
  rw [e] at h
  have g := map_mem φ.toAlgHom y (hy.2 _ h)
  simpa using g

theorem frame_equiv (y : Fin s → F s)
    (hy : ∀ i, coord i ∈ adjoin ℂ (Set.range y)) :
    ∃ φ : F s ≃ₐ[ℂ] F s, ∀ i, φ (coord i) = y i := by
  let T := adjoin ℂ (Set.range y)
  have hT : Algebra.IsAlgebraic T (F s) :=
    ⟨fun x => isAlgebraic_algebraMap (⟨x,contains_all T hy x⟩ : T)⟩
  have h' := IntermediateField.isAlgebraic_adjoin_iff_top.mp hT
  have hi := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite
    ℂ y (coord_indep s).cardinalMk_le_trdeg).1
  let ψ := IsFractionRing.lift (K := F s) (g := (aeval (R := ℂ) y).toRingHom)
    (show Function.Injective (aeval (R := ℂ) y).toRingHom from hi)
  have hψ (p : Params s ℂ) : ψ (pol p) = aeval y p := IsFractionRing.lift_algebraMap _ p
  let f : F s →ₐ[ℂ] F s := { ψ with commutes' := fun c => (hψ (C c)).trans (aeval_C y c) }
  have hf (i : Fin s) : f (coord i) = y i := (hψ (X i)).trans (aeval_X y i)
  have hsurj : Function.Surjective f := by
    intro z
    have hz : z ∈ T := contains_all T hy z
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact ⟨coord i,hf i⟩
    | algebraMap a => exact ⟨_,f.commutes a⟩
    | add x y hx hy hi hj =>
      obtain ⟨b,rfl⟩ := hi
      obtain ⟨c,rfl⟩ := hj
      exact ⟨_,map_add f b c⟩
    | inv x hx hi =>
      obtain ⟨b,rfl⟩ := hi
      exact ⟨_,map_inv₀ f b⟩
    | mul x y hx hy hi hj =>
      obtain ⟨b,rfl⟩ := hi
      obtain ⟨c,rfl⟩ := hj
      exact ⟨_,map_mul f b c⟩
  exact ⟨AlgEquiv.ofBijective f ⟨f.injective,hsurj⟩,hf⟩

end RPH.Coordinate
