module

public import RPH.SimplePrimeEval

@[expose] public section


/-! Rational primes supporting exceptional finite places. -/
noncomputable section
open NumberField Finset
open scoped Classical
namespace RPH.SimplePrime
variable {k : ℕ} {a : ℕ → Fin k → ℝ} {K : Type} [Field K] [NumberField K]

theorem above_mono {T U : Finset ℕ} (h : T ⊆ U) : above K T ⊆ above K U := by
  intro v hv
  obtain ⟨p,hp,hq,he⟩ := mem_above.mp hv
  exact mem_above.mpr ⟨p,h hp,hq,he⟩

theorem exists_below (S : Finset (FinitePlace K)) :
    ∃ T : Finset ℕ, (∀ p ∈ T, Nat.Prime p) ∧ S ⊆ above K T := by
  have h (v : FinitePlace K) : ∃ p : ℕ, Nat.Prime p ∧ v (p : K) ≠ 1 := by
    obtain ⟨p,_,_,hp,hq,_⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.maximalIdeal.asIdeal
    exact ⟨p,hq,fun he => (place_nat_one v p).mp he hp⟩
  choose p hp using h
  refine ⟨S.image p,?_,fun v hv => mem_above.mpr ⟨p v,mem_image_of_mem _ hv,hp v⟩⟩
  intro q hq
  obtain ⟨v,_,rfl⟩ := mem_image.mp hq
  exact (hp v).1

theorem admissible_iff (f : LocalFrame a K) (T : Finset ℕ) :
    Weighted.Admissible f (above K T) ↔
      ∀ v : FinitePlace K, v ∉ above K T → ∀ i, v.val (f.value (Pi.single i 1)) = 1 :=
  ⟨fun h v hv _ => h v hv _,Weighted.admissible_of_basis f⟩

theorem exists_admissible (f : LocalFrame a K) :
    ∃ T : Finset ℕ, Weighted.Admissible f (above K T) := by
  obtain ⟨S,hS⟩ := Weighted.admissible_exists f
  obtain ⟨T,_,ht⟩ := exists_below S
  exact ⟨T,Weighted.admissible_mono f hS ht⟩

theorem common_admissible {ι : Type} [Fintype ι] {u : ι → ℕ → Fin k → ℝ}
    (f : ∀ i, LocalFrame (u i) K) :
    ∃ T : Finset ℕ, ∀ i, Weighted.Admissible (f i) (above K T) := by
  choose t ht using fun i => exists_admissible (f i)
  exact ⟨univ.biUnion t,fun i => Weighted.admissible_mono _ (ht i)
    (above_mono fun _ hp => mem_biUnion.mpr ⟨i,mem_univ _,hp⟩)⟩

end RPH.SimplePrime
