module

public import RPH.ConjugateSums

@[expose] public section


/-! A separated sum in the base function field forces a root there.
At a specialization every root gives a rational trace. -/
noncomputable section
open Polynomial Module
open scoped Classical
namespace RPH.Conjugate
variable {k : ℕ} {K L : Type} [Field K] [NumberField K] [Field L] [CharZero L]

def permute (τ : L ≃ₐ[ℚ] L) : Equiv.Perm (Emb K L) :=
  AlgEquiv.arrowCongr (AlgEquiv.refl : K ≃ₐ[ℚ] K) τ

theorem permute_apply (τ : L ≃ₐ[ℚ] L) (σ : Emb K L) (b : K) :
    permute τ σ b = τ (σ b) := rfl

theorem transport {F : Family k K} {w : Fin k → L} {x : Emb K L → L}
    (hx : Valid F w x) (τ : L ≃ₐ[ℚ] L) (hw : ∀ i, τ (w i) = w i) :
    Valid F w (fun σ => τ (x ((permute τ).symm σ))) := by
  intro σ
  obtain ⟨ρ,rfl⟩ := (permute τ).surjective σ
  have h : evaluate w (permute τ ρ) = τ.toRingHom.comp (evaluate w ρ) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [evaluate,permute_apply]
    · intro i
      simp [evaluate,hw]
  simp only [h,← Polynomial.map_map,Equiv.symm_apply_apply]
  exact (hx ρ).map (f := τ.toRingHom)

theorem transport_value (x : Emb K L → L) (τ : L ≃ₐ[ℚ] L) (c : K) :
    value c (fun σ => τ (x ((permute τ).symm σ))) = τ (value c x) := by
  unfold value
  rw [map_sum,← Equiv.sum_comp (permute (K := K) τ) (fun σ => σ c * τ (x ((permute τ).symm σ)))]
  simp only [Equiv.symm_apply_apply,permute_apply,map_mul]

abbrev Ω (k : ℕ) (K : Type) [Field K] := AlgebraicClosure (Functions k K)

def inclusion (k : ℕ) (K : Type) [Field K] : Params k K →+* Ω k K :=
  (algebraMap (Functions k K) _).comp (algebraMap _ _)

def indets (k : ℕ) (K : Type) [Field K] (i : Fin k) : Ω k K :=
  inclusion k K (MvPolynomial.X i)

def identity (k : ℕ) (K : Type) [Field K] [NumberField K] : Emb K (Ω k K) :=
  (inclusion k K |>.comp MvPolynomial.C).toRatAlgHom

theorem evaluate_id : evaluate (indets k K) (identity k K) = inclusion k K := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [evaluate,MvPolynomial.eval₂Hom_C]
    rfl
  intro i
  rw [evaluate,MvPolynomial.eval₂Hom_X']
  rfl

theorem generic_no_sum {F : Family k K} (h : ∀ y, ¬ (generic F).IsRoot y) {c : K}
    (hi : Function.Injective (fun x : Tuples F (indets k K) => value c x.val))
    (x : Tuples F (indets k K)) :
    value c x.val ∉ Set.range (algebraMap (Functions k K) (Ω k K)) := by
  intro hm
  have hf (τ : Absolute (Functions k K)) :
      τ (x.val (identity k K)) = x.val (identity k K) := by
    let g := τ.restrictScalars ℚ
    have hw (i : Fin k) : g (indets k K i) = indets k K i :=
      τ.commutes _
    have hs : (permute g).symm (identity k K) = identity k K := by
      apply (permute g).injective
      rw [Equiv.apply_symm_apply]
      ext a
      exact (τ.commutes (algebraMap _ (Functions k K) (MvPolynomial.C a))).symm
    let z : Tuples F (indets k K) := ⟨_,transport x.property g hw⟩
    have hz : z = x := hi (show value c z.val = value c x.val from
      (transport_value x.val g c).trans
        ((InfiniteGalois.mem_range_algebraMap_iff_fixed _).mp hm τ))
    have he := congrArg (fun u : Tuples F (indets k K) => u.val (identity k K)) hz
    change g (x.val ((permute g).symm (identity k K))) = _ at he
    rw [hs] at he
    exact he
  obtain ⟨y,hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr hf
  have hp := x.property (identity k K)
  rw [evaluate_id,inclusion,← Polynomial.map_map,← hy,IsRoot.def,eval_map,eval₂_at_apply] at hp
  exact h y ((map_eq_zero_iff _ (algebraMap _ (Ω k K)).injective).mp hp)

end RPH.Conjugate
