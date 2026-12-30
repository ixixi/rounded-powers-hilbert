module

public import RPH.Classification
public import RPH.Linear
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section


/-! Integer points satisfying a complex polynomial relation after a
surjective affine projection lie on a proper rational hypersurface. -/
noncomputable section
open scoped Classical
open MvPolynomial Matrix
namespace RPH.Image
variable {d k : ℕ} {K : Type} [Field K]

theorem rational_relation {P : Params k ℂ} (hp : P ≠ 0) :
    ∃ Q : Params k ℚ, Q ≠ 0 ∧ ∀ z : Fin k → ℤ,
      eval (fun i => (z i : ℂ)) P = 0 → eval (fun i => (z i : ℚ)) Q = 0 := by
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr (show P.support ≠ ∅ from
    fun h => hp (support_eq_empty.mp h))
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero ℚ (mem_support_iff.mp hm)
  let Q : Params k ℚ := ∑ i ∈ P.support, monomial i (l (P.coeff i))
  have hq : Q.coeff m = l (P.coeff m) := by
    simp [Q, coeff_monomial, hm]
  refine ⟨Q, fun h => hl (by rw [← hq, h]; rfl), ?_⟩
  intro z hz
  rw [← map_zero l, ← hz, eval_eq _ P]
  simp only [Q, map_sum, eval_monomial, Finsupp.prod]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm, ← smul_eq_mul, ← map_smul l, Algebra.smul_def, mul_comm]
  simp

theorem section_project {L : Type} [Field L] (ι : K →+* L)
    (π : (Fin k → K) →ₗ[K] (Fin d → K)) (hπ : Function.Surjective π) (b : Fin d → K) :
    ∃ (u : Params d L →+* Params k L) (r : Params k L →+* Params d L),
      r.comp u = RingHom.id _ ∧ ∀ z : Fin k → ℤ,
        (eval (fun j => (z j : L))).comp u = eval (fun i => ι (π (fun j => (z j : K)) i - b i)) := by
  let A := LinearMap.toMatrix' π
  have hA : Function.Surjective A.mulVec := by
    intro y
    obtain ⟨v, rfl⟩ := hπ y
    exact ⟨v, LinearMap.toMatrix'_mulVec π v⟩
  obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hA
  obtain ⟨r,hr⟩ := Linear.section_pull (A.map ι) (-(ι ∘ b)) (B.map ι)
    (by rw [← Matrix.map_mul, hB]; simp)
  refine ⟨_, _, hr, fun z => ?_⟩
  apply MvPolynomial.ringHom_ext
  · intro q
    simp [Linear.pull]
  · intro i
    rw [← LinearMap.toMatrix'_mulVec π]
    simp [Linear.pull, A, mulVec, dotProduct, sub_eq_add_neg]

theorem closed_image (ι : K →+* ℂ) (π : (Fin k → K) →ₗ[K] (Fin d → K))
    (hπ : Function.Surjective π) (b : Fin d → K) {P : Params d ℂ} (hp : P ≠ 0) :
    PolyThin ℚ {z : Fin k → ℤ | eval (fun i => ι (π (fun j => (z j : K)) i - b i)) P = 0} := by
  obtain ⟨u,r,hr,he⟩ := section_project ι π hπ b
  have hi : Function.Injective u :=
    Function.LeftInverse.injective (g := r) (fun y => DFunLike.congr_fun hr y)
  obtain ⟨Q, hq, hQ⟩ := rational_relation ((map_ne_zero_iff _ hi).mpr hp)
  apply PolyThin.subset (.closed Q hq)
  intro z hz
  apply hQ z
  exact (DFunLike.congr_fun (he z) P).trans hz

end RPH.Image
