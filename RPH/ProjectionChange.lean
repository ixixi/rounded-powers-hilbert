module

public import RPH.Torus
public import RPH.Linear

@[expose] public section


/-! Changing the coordinates on the quotient leaves the generic-fibre
criterion unchanged. The quotient maps may have coefficients in K. -/
noncomputable section
open scoped Classical
open Matrix MvPolynomial
namespace RPH.ProjectionChange

variable {k d l s : ℕ} {K : Type} [Field K]

theorem factor (π : (Fin k → K) →ₗ[K] (Fin d → K))
    (ρ : (Fin k → K) →ₗ[K] (Fin l → K)) (hπ : Function.Surjective π)
    (hρ : Function.Surjective ρ) (hker : π.ker = ρ.ker) :
    ∃ A : (Fin d → K) →ₗ[K] (Fin l → K), Function.Surjective A ∧ ∀ v, A (π v) = ρ v := by
  obtain ⟨B,hB⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hπ)
  have h (v) : (ρ.comp B) (π v) = ρ v := by
    rw [LinearMap.comp_apply, ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker,
      ← hker, LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hB]
    simp
  refine ⟨_, ?_, h⟩
  intro y
  obtain ⟨v,rfl⟩ := hρ y
  exact ⟨π v,h v⟩

def transforms (A : Matrix (Fin l) (Fin d) ℂ) (U : Fin d → Functions s ℂ)
    (Y : Fin l → Functions s ℂ) : Prop :=
  ∀ i, Y i = ∑ j, algebraMap ℂ (Functions s ℂ) (A i j) * U j

theorem span_le {A : Matrix (Fin l) (Fin d) ℂ} {U : Fin d → Functions s ℂ}
    {Y : Fin l → Functions s ℂ} (h : transforms A U Y) :
    IntermediateField.adjoin ℂ (Set.range Y) ≤ IntermediateField.adjoin ℂ (Set.range U) := by
  let T := IntermediateField.adjoin ℂ (Set.range U)
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  rw [h i]
  exact T.sum_mem fun j _ => T.mul_mem (T.algebraMap_mem _)
    (IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self j))

theorem independent {A : Matrix (Fin l) (Fin d) ℂ} {U : Fin d → Functions s ℂ}
    {Y : Fin l → Functions s ℂ} (h : transforms A U Y) (hA : Function.Surjective A.mulVec)
    (hi : AlgebraicIndependent ℂ U) : AlgebraicIndependent ℂ Y := by
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hA
  obtain ⟨r,hr⟩ := Linear.section_pull A 0 B hB
  have hᵢ : Function.Injective (Linear.pull A 0) :=
    Function.LeftInverse.injective (g := r) (fun y => DFunLike.congr_fun hr y)
  have H : (aeval (R := ℂ) U).toRingHom.comp (Linear.pull A 0) = (aeval Y).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro q
      simp [Linear.pull]
    · intro i
      simp [Linear.pull, h i]
  intro P Q e
  apply hᵢ
  apply hi
  exact (DFunLike.congr_fun H P).trans (e.trans (DFunLike.congr_fun H Q).symm)

variable [NumberField K] {a : Fin k → ℝ} (f : Frame a K)

theorem changes (π : (Fin k → K) →ₗ[K] (Fin d → K))
    (ρ : (Fin k → K) →ₗ[K] (Fin l → K)) (hπ : Function.Surjective π)
    (hρ : Function.Surjective ρ) (hker : π.ker = ρ.ker) (c N : ℕ) :
    ∃ A : Matrix (Fin l) (Fin d) ℂ, Function.Surjective A.mulVec ∧
      transforms A (f.pullback π c N) (f.pullback ρ c N) := by
  obtain ⟨A,hA,h⟩ := factor π ρ hπ hρ hker
  let B := LinearMap.toMatrix' A
  have hB : Function.Surjective B.mulVec := by
    intro y
    obtain ⟨x,rfl⟩ := hA y
    exact ⟨x,LinearMap.toMatrix'_mulVec A x⟩
  obtain ⟨C,hC⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hB
  refine ⟨B.map f.incl, Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
    ⟨C.map f.incl,by rw [← Matrix.map_mul,hC]; simp⟩,?_⟩
  have he (v) : f.projected ρ c v = B.mulVec (f.projected π c v) := by
    rw [LinearMap.toMatrix'_mulVec]
    unfold Frame.projected
    split
    · exact (h _).symm
    · exact (map_zero A).symm
  intro i
  unfold Frame.pullback
  simp_rw [he, Matrix.mulVec, dotProduct, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_assoc]

theorem regular (π : (Fin k → K) →ₗ[K] (Fin d → K))
    (ρ : (Fin k → K) →ₗ[K] (Fin l → K)) (hπ : Function.Surjective π)
    (hρ : Function.Surjective ρ) (hker : π.ker = ρ.ker) (c N : ℕ)
    (h : RegularMap (f.pullback π c N)) : RegularMap (f.pullback ρ c N) := by
  obtain ⟨_,hA,h₁⟩ := changes f π ρ hπ hρ hker c N
  obtain ⟨_,_,h₂⟩ := changes f ρ π hρ hπ hker.symm c N
  refine ⟨independent h₁ hA h.1,?_⟩
  dsimp only
  rw [(span_le h₁).antisymm (span_le h₂)]
  exact h.2

end RPH.ProjectionChange
