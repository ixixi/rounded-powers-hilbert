module

public import RPH.PrimitiveAction

@[expose] public section


/-! A single test for a finite Galois extension of the generic field. -/
noncomputable section
open scoped Classical nonZeroDivisors
open Polynomial Filter IntermediateField
namespace RPH.Primitive
theorem equation (K : Type) [Field K] [NumberField K] (k : ℕ)
    (L : Type) [Field L] [Algebra (Functions k K) L]
    [FiniteDimensional (Functions k K) L] [IsGalois (Functions k K) L] :
    ∃ (x : L) (F : Family k K),
      (Functions k K)⟮x⟯ = ⊤ ∧ aeval x (generic F) = 0 ∧
      Irreducible (generic F) ∧ F.natDegree = Module.finrank (Functions k K) L ∧
      Regular (L ≃ₐ[Functions k K] L) (generic F) := by
  let B := Functions k K
  let R := Params k K
  obtain ⟨x,hx⟩ := Field.exists_primitive_element B L
  let P := minpoly B x
  have hp : Irreducible P := minpoly.irreducible (Algebra.IsIntegral.isIntegral _)
  let F := IsLocalization.integerNormalization (nonZeroDivisors R) P
  obtain ⟨b,hb,he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) P
  have hb' : algebraMap R B b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.ne_zero hb)
  change generic F = _ at he
  have he' : generic F = C (algebraMap R B b) * P := by
    rw [he, ← smul_eq_C_mul, algebraMap_smul]
  have hF : Irreducible (generic F) := by
    rw [he']
    exact irreducible_mul_iff.mpr (.inr ⟨hp,isUnit_C.mpr (isUnit_iff_ne_zero.mpr hb')⟩)
  have hdeg : (generic F).natDegree = Module.finrank B L := by
    rw [he',natDegree_C_mul hb']
    exact (Field.primitive_element_iff_minpoly_natDegree_eq B x).mp hx
  have ha : aeval x (generic F) = 0 := by
    rw [he',map_mul]
    exact mul_eq_zero_of_right _ (minpoly.aeval _ _)
  exact ⟨x,F,hx,ha,hF,(generic_degree F).symm.trans hdeg,action x hx _ hF.separable hdeg ha⟩

theorem specialization {k : ℕ} {a : Fin k → ℝ} (U : Uniform a)
    (K : Type) [Field K] [NumberField K] (L : Type) [Field L]
    [Algebra (Functions k K) L] [FiniteDimensional (Functions k K) L]
    [IsGalois (Functions k K) L] :
    ∃ (x : L) (F : Family k K),
      (Functions k K)⟮x⟯ = ⊤ ∧ aeval x (generic F) = 0 ∧ Irreducible (generic F) ∧
      F.natDegree = Module.finrank (Functions k K) L ∧
      Regular (L ≃ₐ[Functions k K] L) (generic F) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
        ∀ z : Fin k → ℤ, logError a m z ≤ c * m → Preserved F z ∧
          Regular (L ≃ₐ[Functions k K] L) (specialize F z) := by
  obtain ⟨x,F,hx,ha,hF,hdeg,hreg⟩ := equation K k L
  obtain ⟨c,hc,h⟩ := U.fixed F (by rw [hdeg]; exact Module.finrank_pos) hF.separable
  refine ⟨x,F,hx,ha,hF,hdeg,hreg,c,hc,?_⟩
  filter_upwards [h] with m hm z hz
  exact ⟨hm z hz,transport hreg (hm z hz).2.2⟩

end RPH.Primitive

