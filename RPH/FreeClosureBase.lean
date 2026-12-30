module

public import RPH.ClosedFibres
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.MvPolynomial.Expand

@[expose] public section

noncomputable section
open scoped Classical
open MvPolynomial
namespace RPH.FreeClosure
open Coordinate Newton StandardSums
variable {s d N : ℕ}

/-! Specialization at fixed loci and descent from an integral model. -/
section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
variable {ι : Type} {x : ι → R} {z : R}

/-- Algebraicity with the evaluation map as coefficient map. -/
def Over (x : ι → R) (z : R) : Prop :=
  letI := (aeval (R := ℂ) x).toAlgebra
  IsAlgebraic (MvPolynomial ι ℂ) z

theorem mapped_eval (f : R →ₐ[ℂ] S) (x : ι → R) :
    f.comp (aeval x) = aeval (f ∘ x) := by
  apply algHom_ext
  intro i
  simp

theorem over_iff (hx : AlgebraicIndependent ℂ x) :
    Over x z ↔ IsAlgebraic (Algebra.adjoin ℂ (Set.range x)) z := by
  let := (aeval (R := ℂ) x).toAlgebra
  exact (isAlgebraic_ringHom_iff_of_comp_eq hx.aevalEquiv (RingHom.id R)
    Function.injective_id rfl).symm

theorem over_map (f : R →ₐ[ℂ] S) (h : Over x z) :
    Over (f ∘ x) (f z) := by
  let := (aeval (R := ℂ) x).toAlgebra
  let := (aeval (R := ℂ) (f ∘ x)).toAlgebra
  exact IsAlgebraic.ringHom_of_comp_eq (RingHom.id (MvPolynomial ι ℂ)) f h
    Function.injective_id (congrArg AlgHom.toRingHom (mapped_eval f x).symm)

theorem over_of_map (f : R →ₐ[ℂ] S) (hf : Function.Injective f)
    (h : Over (f ∘ x) (f z)) : Over x z := by
  let := (aeval (R := ℂ) x).toAlgebra
  let := (aeval (R := ℂ) (f ∘ x)).toAlgebra
  exact IsAlgebraic.of_ringHom_of_comp_eq (RingHom.id (MvPolynomial ι ℂ)) f h
    Function.surjective_id hf (congrArg AlgHom.toRingHom (mapped_eval f x).symm)

theorem fixed [IsDomain R] (h : Over x z) (u : R →ₐ[ℂ] R) (hu : u ∘ x = x)
    (f : R →ₐ[ℂ] S) (hf : AlgebraicIndependent ℂ (f ∘ x)) (he : f.comp u = f) : u z = z := by
  have h' := over_map u h
  rw [hu] at h'
  let := (aeval (R := ℂ) x).toAlgebra
  have hd : IsAlgebraic (MvPolynomial ι ℂ) (u z - z) := IsAlgebraic.sub h' h
  by_contra H
  obtain ⟨p,hp,w,hw⟩ := hd.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr H))
  apply hp
  apply hf
  rw [← mapped_eval,AlgHom.comp_apply,map_zero]
  change aeval x p = _ at hw
  rw [hw,map_mul,map_sub,← AlgHom.comp_apply,he,sub_self,zero_mul]

end

section
variable {R K : Type} [CommRing R] [IsIntegrallyClosed R] [Field K]
variable [Algebra ℂ R] [Algebra ℂ K] [Algebra R K] [IsScalarTower ℂ R K] [IsFractionRing R K]
variable {ι : Type}

theorem fraction_descent (x : ι → R) (hx : AlgebraicIndependent ℂ x)
    (h : ∀ z : R, Over x z → ∃ q : MvPolynomial ι ℂ, aeval x q = z)
    (y : ι → K) (he : (algebraMap R K) ∘ x = y)
    (z : K) (hz : IsAlgebraic (IntermediateField.adjoin ℂ (Set.range y)) z) :
    z ∈ IntermediateField.adjoin ℂ (Set.range y) := by
  let f := IsScalarTower.toAlgHom ℂ R K
  have hf : Function.Injective f := IsFractionRing.injective R K
  subst y
  have hy : AlgebraicIndependent ℂ (f ∘ x) := hx.map' hf
  have ha := (over_iff hy).mpr (IntermediateField.isAlgebraic_adjoin_iff.mp hz)
  let := (aeval (R := ℂ) x).toAlgebra
  let := (aeval (R := ℂ) (f ∘ x)).toAlgebra
  let : IsScalarTower (MvPolynomial ι ℂ) R K :=
    .of_algebraMap_eq fun p => congrArg (fun g : MvPolynomial ι ℂ →ₐ[ℂ] K => g p)
      (mapped_eval f x).symm
  obtain ⟨a,ha₀,hi⟩ := IsAlgebraic.exists_integral_multiple ha
  obtain ⟨p,hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hi.tower_top (A := R))
  have ha' : Over (f ∘ x) (f p) := by
    change Over (f ∘ x) (algebraMap R K p)
    rw [hp]
    exact hi.isAlgebraic
  obtain ⟨q,hq⟩ := h p (over_of_map f hf ha')
  let T := IntermediateField.adjoin ℂ (Set.range (f ∘ x))
  have hm (b : MvPolynomial ι ℂ) : aeval (f ∘ x) b ∈ T := by
    have hle : Algebra.adjoin ℂ (Set.range (f ∘ x)) ≤ T.toSubalgebra :=
      Algebra.adjoin_le (IntermediateField.subset_adjoin _ _)
    apply hle
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨b,rfl⟩
  have he : aeval (f ∘ x) q = aeval (f ∘ x) a * z := by
    nth_rw 1 [← mapped_eval]
    rw [AlgHom.comp_apply,hq]
    rw [Algebra.smul_def] at hp
    exact hp
  have hn : aeval (f ∘ x) a ≠ 0 := (map_ne_zero_iff _ hy).mpr ha₀
  exact (show aeval (f ∘ x) q / aeval (f ∘ x) a = z from
    (div_eq_iff hn).mpr (he.trans (mul_comm _ _))) ▸ T.div_mem (hm q) (hm a)

end

end RPH.FreeClosure
