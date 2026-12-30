module

public import RPHInputs.Results

/-! Proofs of the five comparison statements. The imported library provides
the five auxiliary results P, C, S, V and F. -/

public section
namespace PalomarRPH
open RPH RPH.Covers RPH.Groups Polynomial Filter

/-- Theorem I, conditions (i)–(iv). The exponents are positive and distinct. -/
theorem threshold {X : ℝ} {k : ℕ} (hX : 1 < X) (ha : IsAlgebraic ℚ X) (hk : 0 < k)
    (D : Fin k → ℕ) (hD : ∀ i, 0 < D i) (hi : Function.Injective D)
    (u : ℕ → Fin k → ℤ) (hu : BoundedRounding (powerTuple X D) u) :
    (Main.below X k ↔ UH ℚ u) ∧ (UH ℚ u ↔ AllUH u) ∧
    (AllUH u ↔ Uniform (powerTuple X D)) := by
  exact Final.entryI hX ha hk D hD hi u hu

/-- Theorem I, final sentence. For the first exceptional power β and some q > 0,
the q-th powers of all conjugates of β generate a free abelian group of
rank r(X). Taking this power removes torsion and leaves the rank unchanged. -/
theorem multiplicative_rank {X : ℝ} (hX : 1 < X) (ha : IsAlgebraic ℚ X) {h : ℕ}
    (hm : IsLeast {n : ℕ | 0 < n ∧ (Main.Pisot (X^n) ∨ Main.Salem (X^n))} h) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K)
      (s : K →ₐ[ℚ] ℂ) (β : K), s β = ((X^h : ℝ) : ℂ) ∧ ∃ q : ℕ, 0 < q ∧
      ∃ g : Multiplicative (Fin (Main.threshold_rank (X^h)) → ℤ) →* Kˣ,
        Function.Injective g ∧ g.range = Subgroup.closure
          {u : Kˣ | ∃ σ : K ≃ₐ[ℚ] K, (u : K) = (σ β) ^ q} := by
  obtain ⟨K,_,_,f,x,he,hd⟩ := Frame.exists_consecutive hX ha 1
  let _ := f.galois
  have hc := Coeff.first_collapse he hX hm
  have hp : 0 < Rank.collapse f.incl x := hc ▸ hm.1.1
  have hi : IsIntegral ℤ x := by
    apply IsIntegral.of_pow hm.1.1
    rw [Edge.lift_integral (Edge.lift_pow he h)]
    exact hm.1.2.elim (fun p => p.2.1) (fun p => p.2.1)
  have hd' := dvd_trans (dvd_mul_left _ 2) (hd hp)
  have hs : f.s = Main.threshold_rank (X^h) := by
    rw [← Sparse.threshold_eq he hX hm, hc]
    exact f.rank_link hX (by decide) he hi hp hd'
  rw [← hc] at hd'
  obtain ⟨q,hq⟩ := hd'
  have hq' : 0 < q := Nat.pos_of_dvd_of_pos (show q ∣ f.M from hq ▸ dvd_mul_left _ _) f.pos
  refine ⟨K,inferInstance,inferInstance,f.galois,f.incl,x^h,Edge.lift_pow he h,q,hq',?_⟩
  rw [← hs]
  refine ⟨f.g, f.free, ?_⟩
  rw [f.generated, f.bases x he, hq]
  congr 1
  ext u
  constructor
  · rintro ⟨σ,i,hi⟩
    have h0 : i.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)
    exact ⟨σ, by simpa only [h0, zero_add, pow_one, pow_mul, map_pow] using hi⟩
  · rintro ⟨σ,hu⟩
    exact ⟨σ,0, by simpa [pow_mul] using hu⟩

/-- Section 9.1. Round each coefficient of the geometric-series quintic separately. -/
theorem geometric_quintic :
    ∀ᶠ m : ℕ in atTop,
      SymmetricGroup (fun i : Fin 5 => ⌊((3:ℝ)/2)^((i.val+1)*m)⌋) := by
  exact (Main.quintics Final.proofP Final.proofC Final.proofS Final.proofV Final.proofF).mono
    fun _ h => h.1

/-- Section 9.1. Round the coefficients of the quintic with roots j(3/2)^m for j = 1,…,5. -/
theorem split_quintic :
    ∀ᶠ m : ℕ in atTop,
      SymmetricGroup (fun i : Fin 5 => ⌊(splitFive i:ℝ)*((3:ℝ)/2)^((i.val+1)*m)⌋) := by
  exact (Main.quintics Final.proofP Final.proofC Final.proofS Final.proofV Final.proofF).mono
    fun _ h => h.2

/-- Section 9.6. The two coefficients record the first m fractional decimal digits. -/
theorem decimal_quintic :
    ∀ᶠ m : ℕ in atTop,
      let P : ℚ[X] := Polynomial.X^5 + C (⌊(√2-1)*(10:ℝ)^m⌋ : ℚ) * Polynomial.X +
        C (⌊(√3-1)*(10:ℝ)^m⌋ : ℚ)
      P.natDegree = 5 ∧ P.Separable ∧ Groups.Full P := by
  exact Digits.decimal Final.proofP Final.proofC Final.proofS Final.proofV Final.proofF

end PalomarRPH
