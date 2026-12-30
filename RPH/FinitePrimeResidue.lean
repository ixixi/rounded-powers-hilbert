module

public import RPH.FinitePrimeFactors
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.Invariant.Galois
public import Mathlib.RingTheory.Ideal.Int

@[expose] public section


/-! Reduction of a split monic integer polynomial without identifying
two roots. The Frobenius element acts on the same characteristic-zero
roots for every good prime. -/
open Polynomial NumberField RPH.FinitePrimeKernel RPH.FinitePrimePolynomial
open RPH.FinitePrimeTests RPH.FinitePrimeFactors
noncomputable section
namespace RPH.FinitePrimeResidue
variable {p : ℕ} [Fact (Nat.Prime p)] {v : V} {K : Type} [Field K] [NumberField K]

theorem rational_irr (hi : Irreducible (poly (ZMod p) v)) : Irreducible (poly ℚ v) := by
  rw [← poly_map ℤ (algebraMap ℤ ℚ),
    ← (poly_monic ℤ v).irreducible_iff_irreducible_map_fraction_map]
  exact Monic.irreducible_of_irreducible_map (algebraMap ℤ (ZMod p)) _
    (poly_monic ℤ v) (by rw [poly_map]; exact hi)

theorem reduction (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (p : ℕ) [Fact (Nat.Prime p)] :
    ∃ (L : Type) (_ : Field L) (_ : CharP L p) (π : 𝓞 K →+* L)
      (σ : Gal(K/ℚ)), ∀ x : 𝓞 K, π (galRestrict ℤ ℚ K (𝓞 K) σ x) = π x ^ p := by
  let P := Ideal.span {(p : ℤ)}
  have hP : P ≠ ⊥ := by
    unfold P; rw [ne_eq,Ideal.span_singleton_eq_bot]
    exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) P
  have hu : Q.under ℤ = P := Ideal.LiesOver.over.symm
  have hne := Ideal.ne_bot_of_liesOver_of_ne_bot hP Q
  have : Finite (𝓞 K ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hne
  let := Ideal.Quotient.field Q
  have hc : CharP (𝓞 K ⧸ Q) p := by
    apply (charP_iff _ _).mpr
    intro n
    rw [← map_natCast (Ideal.Quotient.mk Q),Ideal.Quotient.eq_zero_iff_mem]
    rw [← Int.cast_natCast,← eq_intCast (algebraMap ℤ (𝓞 K))]
    change (n:ℤ) ∈ Q.under ℤ ↔ _
    rw [hu,Ideal.mem_span_singleton,Int.natCast_dvd_natCast]
  let := IsIntegralClosure.MulSemiringAction ℤ ℚ K (𝓞 K)
  have := Algebra.isInvariant_of_isGalois ℤ ℚ K (𝓞 K)
  obtain ⟨σ,hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) Q
  refine ⟨𝓞 K ⧸ Q,_,hc,Ideal.Quotient.mk Q,σ,fun x => ?_⟩
  have e := hσ.mk_apply x
  rw [hu,Int.card_ideal_quot] at e
  exact e

abbrev Roots (K : Type) [Field K] [NumberField K] (v : V) :=
  ↥((poly ℚ v).rootSet K)

def integer (x : Roots K v) : 𝓞 K :=
  ⟨x.val,poly ℤ v,poly_monic _ _,by
    have hh := (mem_rootSet.mp x.property).2
    rw [← aeval_def,poly_aeval]; rw [poly_aeval] at hh; exact hh⟩

theorem factors (hs : (poly ℚ v).Separable)
    (ht : ((poly ℚ v).map (algebraMap ℚ K)).Splits) :
    poly K v = ∏ x : Roots K v, (X-C x.val) := by
  classical
  let f := poly ℚ v
  have e : (f.map (algebraMap ℚ K)).roots = Finset.univ.val.map
      (fun x : Roots K v => x.val) := by
    apply (Multiset.Nodup.ext (nodup_roots hs.map)
      (Multiset.Nodup.map Subtype.val_injective Finset.univ.nodup)).mpr
    intro z
    simp only [Multiset.mem_map,Finset.mem_val,Finset.mem_univ,true_and]
    exact ⟨fun hz => ⟨⟨z,(mem_rootSet'.mpr ⟨(poly_monic ℚ v |>.map _).ne_zero,
      by rw [aeval_def,← eval_map]; exact (mem_roots ((poly_monic ℚ v).map _).ne_zero).mp hz⟩)⟩,rfl⟩,
      by rintro ⟨x,rfl⟩; exact (mem_roots ((poly_monic ℚ v).map _).ne_zero).mpr (by
           rw [IsRoot,eval_map,← aeval_def]; exact (mem_rootSet.mp x.property).2)⟩
  rw [← poly_map ℚ (algebraMap ℚ K),ht.eq_prod_roots_of_monic ((poly_monic ℚ v).map _),
    e,Multiset.map_map]
  rfl

theorem integral_factors (hs : (poly ℚ v).Separable)
    (ht : ((poly ℚ v).map (algebraMap ℚ K)).Splits) :
    poly (𝓞 K) v = ∏ x : Roots K v, (X-C (integer x)) := by
  apply Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  rw [poly_map,factors hs ht]
  simp only [Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  rfl


theorem injected {L : Type} [Field L] [CharP L p] (π : 𝓞 K →+* L)
    (hs : (poly ℚ v).Separable) (ht : ((poly ℚ v).map (algebraMap ℚ K)).Splits)
    (hsep : (poly (ZMod p) v).Separable) :
    Function.Injective (fun x : Roots K v => π (integer x)) := by
  have hh : (poly L v).Separable := by
    rw [← poly_map (ZMod p) (ZMod.castHom (dvd_refl p) L)]
    exact hsep.map
  apply separable_prod_X_sub_C_iff.mp
  rw [← poly_map (𝓞 K) π,integral_factors hs ht] at hh
  simpa only [Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hh

theorem reduced_root {L : Type} [Field L] (π : 𝓞 K →+* L)
    (hs : (poly ℚ v).Separable) (ht : ((poly ℚ v).map (algebraMap ℚ K)).Splits)
    (x : Roots K v) : π (integer x)^5 + FinitePrimeSound.val v (π (integer x)) = 0 := by
  rw [← poly_eval,← poly_map (𝓞 K) π,integral_factors hs ht]
  simp only [Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp)

theorem residue_permutation [IsGalois ℚ K] {n : ℕ}
    (hs : (poly ℚ v).Separable) (ht : ((poly ℚ v).map (algebraMap ℚ K)).Splits)
    (hc : p < 300) (hw : witness v p n = true) (hn : 0 < n) :
    ∃ σ : Gal(K/ℚ), (∀ x : Roots K v, σ • x ≠ x) ∧
      (MulAction.toPermHom Gal(K/ℚ) (Roots K v) σ)^n = 1 := by
  obtain ⟨L,hL,hp,π,σ,hσ⟩ := reduction K p
  let r : Roots K v → L := fun x => π (integer x)
  have hsep : (poly (ZMod p) v).Separable :=
    (galois_poly_separable p (p^n) (dvd_pow_self _ hn.ne')).of_dvd
      ((check_iff _ hc n).mp hw).2
  have hr : Function.Injective r := injected π hs ht hsep
  have hstep (x : Roots K v) : r (σ • x) = r x ^ p := by
    change π (integer (σ • x)) = π (integer x) ^ p
    rw [← hσ]
    congr 1
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    rw [algebraMap_galRestrict_apply]
    rfl
  have hv (x : Roots K v) := witness_ok hc hw (reduced_root π hs ht x)
  refine ⟨σ,fun x hx => (hv x).1 ((hstep x).symm.trans (congrArg r hx)),?_⟩
  let τ := MulAction.toPermHom Gal(K/ℚ) (Roots K v) σ
  have hx (x : Roots K v) (j : ℕ) : r ((τ^j) x) = r x ^ (p^j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,show ∀ x, τ x = σ • x from fun _ => rfl,
        hstep,ih,pow_succ,← pow_mul]
  ext x : 1
  exact hr ((hx x n).trans (hv x).2)

end RPH.FinitePrimeResidue
