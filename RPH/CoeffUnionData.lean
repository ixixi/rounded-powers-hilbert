module

public import RPH.CoeffUnion

@[expose] public section


/-! From a single real-valued Laurent polynomial to the place-indexed
input. Only the coefficients in the distinguished embedding are given. -/
noncomputable section
open scoped Classical
open Multiplicative
namespace RPH
variable {k M : ℕ} {K : Type} [Field K] [NumberField K]

/-- The vector of Laurent coefficients at the distinguished embedding.
The exact values b are required to be real. -/
structure LaurentSeed (b : ℕ → Fin k → ℝ) (K : Type) [Field K] [NumberField K] where
  [galois : IsGalois ℚ K]
  incl : K →ₐ[ℚ] ℂ
  s : ℕ
  g : Multiplicative (Fin s → ℤ) →* Kˣ
  free : Function.Injective g
  stable : ∀ (σ : K ≃ₐ[ℚ] K) (u : Fin s → ℤ), ∃ v : Fin s → ℤ,
    (g (ofAdd v) : K) = σ (g (ofAdd u))
  p : (Fin s → ℤ) →₀ (Fin k → K)
  real : ∀ n i, incl (∑ u ∈ p.support, (g (ofAdd u) : K)^n * p u i) = (b n i : ℂ)

namespace LaurentSeed
variable {b : ℕ → Fin k → ℝ} (A : LaurentSeed b K)

def value (u : Fin A.s → ℤ) : K := A.g (ofAdd u)

theorem value_injective : Function.Injective A.value :=
  fun _ _ h => ofAdd.injective (A.free (Units.ext h))

def orbit : Finset (Fin A.s → ℤ) :=
  A.p.support ∪ Finset.univ.biUnion fun σ : K ≃ₐ[ℚ] K =>
    A.p.support.image fun u => (A.stable σ u).choose

def seed : K → Fin k → K := Function.extend A.value A.p (fun _ => 0)

theorem seed_value (u : Fin A.s → ℤ) : A.seed (A.value u) = A.p u :=
  A.value_injective.extend_apply _ _ _

theorem orbit_covers (x : K) (h : A.seed x ≠ 0) (σ : K ≃ₐ[ℚ] K) :
    ∃ u ∈ A.orbit, A.value u = σ x := by
  by_cases he : ∃ u, A.value u = x
  · obtain ⟨u,rfl⟩ := he
    rw [A.seed_value] at h
    exact ⟨_,Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨σ,Finset.mem_univ _,Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr h)⟩),
      (A.stable σ u).choose_spec⟩
  exact (h (Function.extend_apply' _ (fun _ => 0) x he)).elim

theorem evaluate (n : ℕ) (i : Fin k) :
    A.incl (∑ u ∈ A.orbit, A.value u ^ n * A.p u i) = (b n i : ℂ) := by
  rw [← A.real]
  apply congrArg A.incl
  symm
  apply Finset.sum_subset (show A.p.support ⊆ A.orbit from Finset.subset_union_left)
  intro u _ hu
  have hz := not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hu)
  simp [hz]

/-- A period-one frame, with all its later coefficients forced by the
Laurent formula. Its conjugate charts agree by uniqueness of power sums. -/
def frame : LocalFrame b K where
  galois := A.galois
  incl := A.incl
  M := 1
  pos := Nat.one_pos
  s := A.s
  g := A.g
  free := A.free
  support := A.orbit
  seed := fun t x => x^t • A.seed x
  covers := fun _ x h => A.orbit_covers x (fun e => h (by rw [e,smul_zero]))
  lift := by
    intro t n i
    rw [one_mul,← A.evaluate]
    apply congrArg A.incl
    apply Finset.sum_congr rfl
    intro u _
    change A.value u ^ n * (A.value u ^ t * A.seed (A.value u) i) = _
    rw [A.seed_value,← mul_assoc,← pow_add]

theorem transport (σ : K ≃ₐ[ℚ] K) (u v : Fin A.s → ℤ)
    (h : A.value v = σ (A.value u)) :
    A.frame.coeff 0 (.inl σ) (A.value u) = σ.symm ∘ A.p v := by
  change σ.symm ∘ ((σ (A.value u))^0 • A.seed (σ (A.value u))) = _
  rw [pow_zero,one_smul,← h,A.seed_value]

theorem identity (u : Fin A.s → ℤ) :
    A.frame.coeff 0 (.inl 1) (A.value u) = A.p u :=
  A.transport 1 u u rfl

def input : LocalInput k K where
  galois := A.galois
  incl := A.incl
  s := A.s
  g := A.g
  free := A.free
  stable := A.stable
  support := A.orbit
  p := fun v u => A.frame.coeff 0 v (A.value u)
  covers := by
    intro v u h
    obtain ⟨w,hw,he⟩ := A.frame.support_of_chart h
    exact A.value_injective he ▸ (show w ∈ A.orbit from hw)
  finite_zero := fun _ _ => rfl
  same := fun σ h => funext fun u => A.frame.same σ 1 h 0 (A.value u)
  transport := by
    intro σ u v h
    rw [A.identity,A.transport σ u v h]
    funext i
    exact (σ.apply_symm_apply _).symm

theorem input_center : A.input.center = b := by
  funext n i
  apply Complex.ofReal_injective
  rw [← A.input.center_real,← A.evaluate]
  apply congrArg A.incl
  apply Finset.sum_congr rfl
  intro u _
  exact congrArg (A.value u ^ n * ·) (congrFun (A.identity u) i)

end LaurentSeed

namespace Main
open RPH.Covers RPH.Series RPH.VojtaUse RPH.LocalInput
variable {a : ℕ → Fin k → ℝ} {b : Fin M → ℕ → Fin k → ℝ}

/-- No local charts, shifted data, or common error constant are
required as additional inputs to the criterion. -/
theorem laurent_seed_result (hp : BranchPurity) (hc : Splitting.Comparison)
    (hs : OAI.NumberTheory.Vojta.Setup) (hv : Truncated) (hr : LogForm.RegularFactorial)
    (A : ∀ c, LaurentSeed (b c) K) (hM : 0 < M)
    (ha : ∀ c : Fin M, BoundedDiff (fun n => a (M*n+c.val)) (b c)) :
    let P := fun c => (A c).input
    (∀ c : Fin M, (P c).frame.GoodAt 0 ↔ UniformOn a {m | m % M = c.val}) ∧
    UniformOn a {m | passes P hM m} ∧
    (∀ C : ℝ, ∃ T, GeometricThin ℚ T ∧ ∀ m, ¬ passes P hM m →
      ∀ x, Visits.window a m C x → coords ℚ x ∈ T) ∧
    ∀ z, BoundedRoundingAt a z →
      ((∀ c, (P c).frame.GoodAt 0) ↔ UH ℚ z) ∧
      (UH ℚ z ↔ AllUH z) ∧ (AllUH z ↔ UniformAt a) ∧
        Visits.Maximum z (Visits.rate M (passes P hM)) :=
  laurent_result hp hc hs hv hr (fun c => (A c).input) hM
    (fun c => by rw [(A c).input_center]; exact ha c)

end Main
end RPH
