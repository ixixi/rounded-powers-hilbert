module

public import RPH.Survivors
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section


/-! The first d positive power sums and the first d elementary symmetric
functions generate the same algebra. This suffices to transfer both
conditions in RegularMap, including for the empty tuple. -/
noncomputable section
open scoped Classical
open MvPolynomial Finset
namespace RPH.Newton

variable {s d : ℕ} {ι : Type} {K : Type} [Field K] [Algebra ℂ K]

theorem independent_of_le {x y : Fin d → K}
    (hle : Algebra.adjoin ℂ (Set.range x) ≤ Algebra.adjoin ℂ (Set.range y))
    (hx : AlgebraicIndependent ℂ x) : AlgebraicIndependent ℂ y := by
  let S := Algebra.adjoin ℂ (Set.range y)
  let x' : Fin d → S := fun i => ⟨x i,hle (Algebra.subset_adjoin (Set.mem_range_self i))⟩
  let y' : Fin d → S := fun i => ⟨y i,Algebra.subset_adjoin (Set.mem_range_self i)⟩
  let B := Algebra.adjoin ℂ (Set.range y')
  have hB : B.map S.val = S := by
    rw [AlgHom.map_adjoin,← Set.range_comp]
    rfl
  have hall (a : S) : a ∈ B := by
    have ha : (a : K) ∈ B.map S.val := by rw [hB]; exact a.property
    obtain ⟨b,hb,he⟩ := ha
    exact (Subtype.ext he : b = a) ▸ hb
  have ha : Algebra.IsAlgebraic B S :=
    ⟨fun a => isAlgebraic_algebraMap (⟨a,hall a⟩ : B)⟩
  have hx' : AlgebraicIndependent ℂ x' := AlgebraicIndependent.of_comp S.val hx
  have hy' := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite
    ℂ y' hx'.cardinalMk_le_trdeg
  exact hy'.1.map' (f := S.val) Subtype.val_injective

theorem field_le {x y : Fin d → K}
    (hle : Algebra.adjoin ℂ (Set.range x) ≤ Algebra.adjoin ℂ (Set.range y)) :
    IntermediateField.adjoin ℂ (Set.range x) ≤ IntermediateField.adjoin ℂ (Set.range y) := by
  apply IntermediateField.adjoin_le_iff.mpr
  have h : Algebra.adjoin ℂ (Set.range y) ≤ (IntermediateField.adjoin ℂ (Set.range y)).toSubalgebra :=
    Algebra.adjoin_le (IntermediateField.subset_adjoin ℂ _)
  exact fun _ h' => h (hle (Algebra.subset_adjoin h'))

theorem transfer {x y : Fin d → Functions s ℂ}
    (h : Algebra.adjoin ℂ (Set.range x) = Algebra.adjoin ℂ (Set.range y))
    (hx : RegularMap x) : RegularMap y := by
  refine ⟨independent_of_le h.le hx.1,?_⟩
  dsimp only
  rw [← (field_le h.le).antisymm (field_le h.ge)]
  exact hx.2

variable [Fintype ι]

def P (v : ι → K) (n : ℕ) : K := ∑ i, v i ^ n

def E (v : ι → K) (n : ℕ) : K := aeval v (esymm ι ℂ n)

def first (d : ℕ) (f : ℕ → K) (i : Fin d) : K := f (i.val+1)

theorem first_mem {f : ℕ → K} {k : ℕ} (h₀ : 0 < k) (h : k ≤ d) :
    f k ∈ Algebra.adjoin ℂ (Set.range (first d f)) :=
  Algebra.subset_adjoin ⟨⟨k-1,by omega⟩,congrArg f (Nat.sub_add_cancel h₀)⟩

theorem identity (v : ι → K) (k : ℕ) (h : 0 < k) :
    P v k = (-1 : K) ^ (k + 1) * k * E v k -
      ∑ a ∈ antidiagonal k with a.1 ∈ Set.Ioo 0 k, (-1 : K) ^ a.1 * E v a.1 * P v a.2 := by
  simpa only [P,E,MvPolynomial.psum,map_sub,map_mul,map_pow,map_neg,map_one,map_natCast,
    map_sum,aeval_X] using congrArg (aeval v) (psum_eq_mul_esymm_sub_sum ι ℂ k h)


theorem simultaneous (v : ι → K) (S : Subalgebra ℂ K)
    (h : ∀ j : ℕ, 0 < j → j ≤ d → P v j ∈ S ∨ E v j ∈ S) (j : ℕ)
    (h₀ : 0 < j) (hj : j ≤ d) : P v j ∈ S ∧ E v j ∈ S := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hh :
        ∑ a ∈ antidiagonal j with a.1 ∈ Set.Ioo 0 j, (-1 : K) ^ a.1 * E v a.1 * P v a.2 ∈ S := by
      apply S.sum_mem
      intro a ha
      obtain ⟨ha,h₁,h₂⟩ := mem_filter.mp ha
      rw [mem_antidiagonal] at ha
      have he := (ih a.1 h₂ h₁ (by omega)).2
      have hp := (ih a.2 (by omega) (by omega) (by omega)).1
      exact S.mul_mem (S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) _) he) hp
    let c := (-1 : ℂ) ^ (j+1) * j
    have hc : c ≠ 0 := mul_ne_zero (pow_ne_zero _ (by simp)) (Nat.cast_ne_zero.mpr h₀.ne')
    have hs : algebraMap ℂ K c = (-1 : K)^(j+1)*j := by simp [c]
    rcases h j h₀ hj with hp | he
    · refine ⟨hp,?_⟩
      have H := S.add_mem hp hh
      rw [identity v j h₀,sub_add_cancel,← hs,← Algebra.smul_def] at H
      simpa [hc] using S.smul_mem H c⁻¹
    · refine ⟨?_,he⟩
      rw [identity v j h₀,← hs,← Algebra.smul_def]
      exact S.sub_mem (S.smul_mem he c) hh

theorem same_algebra (v : ι → K) (d : ℕ) :
    Algebra.adjoin ℂ (Set.range (first d (P v))) = Algebra.adjoin ℂ (Set.range (first d (E v))) := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact (simultaneous v _ (fun _ h₀ hj => .inr (first_mem h₀ hj))
      (i.val+1) (Nat.succ_pos _) i.isLt).1
  · apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact (simultaneous v _ (fun _ h₀ hj => .inl (first_mem h₀ hj))
      (i.val+1) (Nat.succ_pos _) i.isLt).2

theorem regular_iff (v : ι → Functions s ℂ) (d : ℕ) :
    RegularMap (Survivors.sums d v) ↔ RegularMap (first d (E v)) :=
  ⟨transfer (same_algebra v d), transfer (same_algebra v d).symm⟩

end RPH.Newton
