module

public import RPH.Torus

@[expose] public section


/-! Bounded rounding gives only finitely many projected shifts.
The proof uses all complex embeddings and does not require rationality of π. -/
noncomputable section
open NumberField
open scoped Classical
namespace RPH
variable {k d : ℕ} {K : Type} [Field K]

def clearable (x : ℕ → K) : Prop :=
  ∃ d : K, d ≠ 0 ∧ IsIntegral ℤ d ∧ ∀ n, IsIntegral ℤ (d * x n)

theorem clearable.term [NumberField K] (c : K) (x : ℕ → K) (hx : ∀ n, IsIntegral ℤ (x n)) :
    clearable (fun n => c * x n) := by
  obtain ⟨a,b,hb,h⟩ := IsFractionRing.div_surjective (𝓞 K) c
  have hb' : algebraMap (𝓞 K) K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  refine ⟨_,hb',b.property,fun n => ?_⟩
  rw [← mul_assoc, mul_comm _ c, ← (div_eq_iff hb').mp h]
  exact a.property.mul (hx n)

theorem clearable.zero : clearable (fun _ => (0 : K)) :=
  ⟨1,one_ne_zero,isIntegral_one,by simp [isIntegral_zero]⟩

theorem clearable.add {x y : ℕ → K} (hx : clearable x) (hy : clearable y) :
    clearable (fun n => x n + y n) := by
  obtain ⟨a,ha,hi,hx⟩ := hx
  obtain ⟨b,hb,hj,hy⟩ := hy
  refine ⟨_,mul_ne_zero ha hb,hi.mul hj, fun n => ?_⟩
  rw [mul_add, mul_comm a b, mul_assoc, mul_comm b a, mul_assoc]
  exact (hj.mul (hx n)).add (hi.mul (hy n))

theorem clearable.sum {ι : Type} (s : Finset ι) (x : ι → ℕ → K)
    (hx : ∀ i ∈ s, clearable (x i)) : clearable (fun n => ∑ i ∈ s, x i n) := by
  induction s using Finset.induction_on with
  | empty => simpa using (clearable.zero (K := K))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hx _ (Finset.mem_insert_self ..)).add
      (ih (fun j hj => hx j (Finset.mem_insert_of_mem hj)))

def boundedAt (φ : K →+* ℂ) (x : ℕ → K) : Prop := ∃ B : ℝ, ∀ n, ‖φ (x n)‖ ≤ B

theorem boundedAt.mul (φ : K →+* ℂ) {x : ℕ → K} (hx : boundedAt φ x) (c : K) :
    boundedAt φ (fun n => c * x n) := by
  obtain ⟨B,hB⟩ := hx
  refine ⟨‖φ c‖ * B, fun n => ?_⟩
  rw [map_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)

theorem boundedAt.add {φ : K →+* ℂ} {x y : ℕ → K} (hx : boundedAt φ x)
    (hy : boundedAt φ y) : boundedAt φ (fun n => x n + y n) := by
  obtain ⟨B,hB⟩ := hx
  obtain ⟨C,hC⟩ := hy
  refine ⟨B+C, fun n => ?_⟩
  rw [map_add]
  exact (norm_add_le ..).trans (add_le_add (hB n) (hC n))

theorem boundedAt.sum {ι : Type} (φ : K →+* ℂ) (s : Finset ι) (x : ι → ℕ → K)
    (hx : ∀ i ∈ s, boundedAt φ (x i)) : boundedAt φ (fun n => ∑ i ∈ s, x i n) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hx _ (Finset.mem_insert_self ..)).add
      (ih (fun j hj => hx j (Finset.mem_insert_of_mem hj)))

theorem clearable.finite [NumberField K] {x : ℕ → K} (hx : clearable x) (hb : ∀ φ, boundedAt φ x) :
    (Set.range x).Finite := by
  obtain ⟨d,hd,_,hi⟩ := hx
  choose B hB using fun φ => boundedAt.mul φ (hb φ) d
  obtain ⟨C,hC⟩ := Finite.exists_le B
  apply Set.Finite.of_finite_image (f := fun y => d * y) _ (mul_right_injective₀ hd).injOn
  apply (Embeddings.finite_of_norm_le K ℂ C).subset
  rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
  exact ⟨hi n, fun φ => (hB φ n).trans (hC φ)⟩

theorem pi_coordinates (π : (Fin k → K) →ₗ[K] (Fin d → K)) (x : Fin k → K) (i : Fin d) :
    π x i = ∑ j, π (Pi.single j 1) i * x j := by
  have h := congrArg (fun y => π y i) ((Pi.basisFun K (Fin k)).sum_repr x)
  simp only [map_sum, Finset.sum_apply, Pi.basisFun_repr, Pi.basisFun_apply,
    map_smul, Pi.smul_apply, smul_eq_mul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

namespace Frame
variable [NumberField K] {a : Fin k → ℝ} (f : Frame a K)

def projectedValue (π : (Fin k → K) →ₗ[K] (Fin d → K)) (c n : ℕ) : Fin d → K :=
  ∑ u ∈ f.support, (f.value u)^n • f.projected π c u

def shift (π : (Fin k → K) →ₗ[K] (Fin d → K)) (c : ℕ)
    (z : ℕ → Fin k → ℤ) (n : ℕ) : Fin d → K :=
  π (fun j => (z (f.M*n+c) j : K)) - f.projectedValue π c n

theorem value_injective : Function.Injective f.value := by
  intro u v h
  exact Multiplicative.ofAdd.injective (f.free (Units.ext h))

theorem chart_sum (σ : K ≃ₐ[ℚ] K) (c n : ℕ) :
    ∑ u ∈ f.support, (f.value u)^n • chart f.b f.M c (.inl σ) (f.value u) =
      fun j => σ.symm (f.b j ^ (f.M*n+c)) := by
  ext j
  obtain ⟨u,hu,hv⟩ := f.covers σ.symm j
  change f.value u = _ at hv
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem u hu]
  · simp [chart, hv, pow_add, pow_mul]
  · intro v _ hne
    have h : σ (f.value v) ≠ f.b j ^ f.M := by
      intro h'
      apply hne
      apply f.value_injective
      rw [hv, ← h', σ.symm_apply_apply]
    simp [chart,h]

theorem shift_clearable (π : (Fin k → K) →ₗ[K] (Fin d → K)) {c : ℕ}
    (hk : LinearMap.ker π = f.W c) (z : ℕ → Fin k → ℤ) (i : Fin d) :
    clearable (fun n => f.shift π c z n i) := by
  have h₁ : clearable (fun n => π (fun j => (z (f.M*n+c) j : K)) i) := by
    rw [show (fun n => π (fun j => (z (f.M*n+c) j : K)) i) =
      (fun n => ∑ j, π (Pi.single j 1) i * (z (f.M*n+c) j : K)) from
        funext fun n => pi_coordinates π _ _]
    exact clearable.sum _ (fun j n => π (Pi.single j 1) i * (z (f.M*n+c) j : K))
      (fun j _ => clearable.term _ _ (fun n => isIntegral_intCast _))
  simp only [shift, Pi.sub_apply, sub_eq_add_neg]
  apply h₁.add
  simp only [projectedValue, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_neg_distrib]
  refine clearable.sum _ (fun u n => -(f.value u ^ n * f.projected π c u i)) ?_
  intro u _
  by_cases hu : f.projected π c u = 0
  · simpa [hu] using (clearable.zero (K := K))
  have hval : IsIntegral ℤ (f.value u) := by
    unfold projected at hu
    split at hu
    next h => exact projected_integral π hk h.choose_spec hu
    next => exact (hu rfl).elim
  simp only [mul_comm _ (f.projected π c u i), ← neg_mul]
  exact clearable.term _ _ (fun n => hval.pow n)

theorem shiftsplit (π : (Fin k → K) →ₗ[K] (Fin d → K)) (c : ℕ)
    (z : ℕ → Fin k → ℤ) (σ : K ≃ₐ[ℚ] K) (n : ℕ) :
    f.shift π c z n =
      π (fun j => (z (f.M*n+c) j : K) - σ.symm (f.b j ^ (f.M*n+c))) +
      ∑ u ∈ f.support, (f.value u)^n •
        (π (chart f.b f.M c (.inl σ) (f.value u)) - f.projected π c u) := by
  have h := congrArg π (f.chart_sum σ c n)
  rw [map_sum] at h
  simp only [map_smul] at h
  simp only [smul_sub, Finset.sum_sub_distrib, h]
  change _ = π ((fun j => (z (f.M*n+c) j : K)) -
    (fun j => σ.symm (f.b j ^ (f.M*n+c)))) + _
  rw [map_sub, sub_add_sub_cancel]
  rfl

theorem shift_bounded (π : (Fin k → K) →ₗ[K] (Fin d → K)) {c : ℕ}
    (hk : LinearMap.ker π = f.W c) {z : ℕ → Fin k → ℤ} (hz : BoundedRounding a z)
    (i : Fin d) (φ : K →+* ℂ) : boundedAt φ (fun n => f.shift π c z n i) := by
  let : IsGalois ℚ K := f.galois
  obtain ⟨τ,rfl⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ)
    f.incl.toRingHom φ (Subsingleton.elim _ _)
  let σ := τ.symm
  let ψ : K →+* ℂ := f.incl.toRingHom.comp σ.toRingEquiv.toRingHom
  let e : Fin k → ℕ → K :=
    fun j n => (z (f.M*n+c) j : K) - σ.symm (f.b j ^ (f.M*n+c))
  have he (j : Fin k) : boundedAt ψ (e j) := by
    obtain ⟨B,hB⟩ := hz
    refine ⟨B,fun n => ?_⟩
    change ‖f.incl (σ (_ - σ.symm _))‖ ≤ B
    rw [map_sub, map_intCast, σ.apply_symm_apply, map_sub, map_intCast, map_pow, f.lift]
    simpa using (show ‖(((z (f.M*n+c) j : ℝ) - a j ^ (f.M*n+c) : ℝ) : ℂ)‖ ≤ B
      by rw [Complex.norm_real]; exact hB _ j)
  have hep : boundedAt ψ (fun n => π (fun j => e j n) i) := by
    rw [show (fun n => π (fun j => e j n) i) =
      (fun n => ∑ j, π (Pi.single j 1) i * e j n) from
        funext fun n => pi_coordinates π _ _]
    exact boundedAt.sum ψ _ (fun j n => π (Pi.single j 1) i * e j n)
      (fun j _ => (he j).mul _ _)
  simp_rw [f.shiftsplit π c z σ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply hep.add
  refine boundedAt.sum ψ _ (fun u n => f.value u ^ n *
    (π (chart f.b f.M c (.inl σ) (f.value u)) - f.projected π c u) i) ?_
  intro u _
  by_cases hu : grows f.incl (.inl σ) (f.value u)
  · rw [f.projected_eq π c hk u hu]
    exact ⟨0, by simp⟩
  · have hl : ‖ψ (f.value u)‖ ≤ 1 := le_of_not_gt hu
    have hb : boundedAt ψ (fun n => f.value u ^ n) := by
      refine ⟨1, fun n => ?_⟩
      rw [map_pow, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hl
    simp only [mul_comm (f.value u ^ _)]
    exact hb.mul _ _

theorem finite_shifts (π : (Fin k → K) →ₗ[K] (Fin d → K)) {c : ℕ}
    (hk : LinearMap.ker π = f.W c) {z : ℕ → Fin k → ℤ} (hz : BoundedRounding a z) :
    (Set.range (f.shift π c z)).Finite := by
  have h (i : Fin d) := (f.shift_clearable π hk z i).finite (f.shift_bounded π hk hz i)
  apply (Set.Finite.pi h).subset
  rintro _ ⟨n,rfl⟩ i _
  exact ⟨n,rfl⟩

end Frame
end RPH
