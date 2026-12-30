module

public import RPH.OrderedSimple

@[expose] public section


/-! Freezing every coefficient above the line at an independent
tuple satisfies the critical-value tests, even when the identification
of the algebraically closed fields moves the original constants. -/
noncomputable section
open Polynomial
namespace RPH.Ordered
open Critical
variable {s d : ℕ} {K : Type} [Field K] [Algebra ℂ K]

theorem ordinary_guard (e : K ≃+* ℂ) (hd : 2 ≤ d)
    (v : Fin (d-1) → K) (hi : AlgebraicIndependent ℂ v) :
    Free (form d (e ∘ v)) ∧ Pair (form d (e ∘ v)) := by
  let : Algebra ℂ ℂ := (e.toRingHom.comp (algebraMap ℂ K)).toAlgebra
  let f : K →ₐ[ℂ] ℂ := {e.toRingHom with commutes' := fun _ => rfl}
  have h : AlgebraicIndependent ℂ (e ∘ v) := hi.map' (f := f) e.injective
  obtain ⟨w,hw,hw'⟩ := choose_free hd le_rfl _ h
  obtain ⟨u,hu,hu'⟩ := choose_pair hd le_rfl _ h
  rw [show w = e ∘ v from hw] at hw'
  rw [show u = e ∘ v from hu] at hu'
  exact ⟨hw',hu'⟩

theorem product_guard (e : K ≃+* ℂ) (hd : 2 ≤ d) {c : ℂ} (hc : c ≠ 0)
    (v : Fin (d-2) → K) (hi : AlgebraicIndependent ℂ v) :
    Product d (prodForm d (e (algebraMap ℂ K c)) (e ∘ v)) := by
  let : Algebra ℂ ℂ := (e.toRingHom.comp (algebraMap ℂ K)).toAlgebra
  let f : K →ₐ[ℂ] ℂ := {e.toRingHom with commutes' := fun _ => rfl}
  have h : AlgebraicIndependent ℂ (e ∘ v) := hi.map' (f := f) e.injective
  obtain ⟨w,hw,hw'⟩ := choose_product hd le_rfl hc _ h
  rw [show w = e ∘ v from hw] at hw'
  exact hw'

open RationalCover

theorem ordinary_points (e : K ≃+* ℂ) (v : Fin (s+1) → K)
    (hi : AlgebraicIndependent ℂ v) :
    (Groups.monicFamily (e ∘ v)).Separable ∧
    (Groups.monicFamily (e ∘ v)).eval 0 ≠ 0 ∧
    (Groups.monicFamily (e ∘ v)).eval 2 ≠ 0 ∧
    (Groups.monicFamily (e ∘ v)).eval (-2) ≠ 0 := by
  let : Algebra ℂ ℂ := (e.toRingHom.comp (algebraMap ℂ K)).toAlgebra
  let f : K →ₐ[ℂ] ℂ := {e.toRingHom with commutes' := fun _ => rfl}
  have h : AlgebraicIndependent ℂ (e ∘ v) := hi.map' (f := f) e.injective
  refine ⟨sep_ordinary _ h,?_,?_,?_⟩
  · have hv := h.transcendental (Fin.last s)
    rw [← coeff_zero_eq_eval_zero,← show s+1-((Fin.last s).val+1) = 0 by simp,
      Joint.coeff_family]
    exact hv.ne_zero
  · simpa only [map_ofNat, map_neg] using unmarked _ h 2 (by norm_num)
  · simpa only [map_ofNat, map_neg] using unmarked _ h (-2) (by norm_num)

theorem product_points (e : K ≃+* ℂ) (v : Fin s → K) (hi : AlgebraicIndependent ℂ v)
    {c : ℂ} (hc : c ≠ 0) :
    (Groups.monicFamily (Fin.snoc (e ∘ v) (e (algebraMap ℂ K c)))).Separable := by
  let : Algebra ℂ ℂ := (e.toRingHom.comp (algebraMap ℂ K)).toAlgebra
  let f : K →ₐ[ℂ] ℂ := {e.toRingHom with commutes' := fun _ => rfl}
  have h : AlgebraicIndependent ℂ (e ∘ v) := hi.map' (f := f) e.injective
  exact sep_product _ h c hc

theorem regular_value {f : ℂ[X]} (h : Simple f.derivative f) {t : ℂ}
    (hs : (f - C t).Separable) : t ∉ critical f := by
  rw [Separable, isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ] at hs
  intro ht
  obtain ⟨x,hx,rfl⟩ := critical_eq h ▸ (show t ∈ (↑(critical f) : Set ℂ) from ht)
  change f.derivative.eval x = 0 at hx
  simpa [hx] using hs x

theorem regular_product {f : ℂ[X]} (hf : f.eval 0 ≠ 0) (h : Product d f) {t : ℂ}
    (hs : (f + C t * X).Separable) : t ∉ prodPoints f := by
  rw [Separable, isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ] at hs
  intro ht
  have he : ↑(prodPoints f) =
      (fun x => -f.eval x / x) '' {x | (numer f).eval x = 0} :=
    imageRoots_eq _ _ h.2.2.2.2.1.ne_zero
  obtain ⟨x,hx,rfl⟩ := he ▸ (show t ∈ (↑(prodPoints f) : Set ℂ) from ht)
  obtain ⟨hn,hv⟩ := prod_value hf (x := x) hx
  specialize hs x
  simp [div_mul_cancel₀ _ hn] at hs
  rw [eval_neg] at hv
  exact hs (by rw [← hv]; ring)

end RPH.Ordered
