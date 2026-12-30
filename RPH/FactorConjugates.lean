module

public import RPH.TraceEstimate
public import RPH.Nonvanishing

@[expose] public section


/-! Coefficientwise descent of the full product of conjugates. The
integer zero used in specialization is preserved under descent. -/
noncomputable section
open Polynomial Module
open scoped Classical
namespace RPH.Factor
open Conjugate Trace
variable {k : ℕ} {K : Type} [Field K] [NumberField K]

def conjugates (A : Params k K) : Params k (AlgebraicClosure ℚ) :=
  ∏ σ : Emb K (AlgebraicClosure ℚ), MvPolynomial.map σ.toRingHom A

theorem conjugates_ne {A : Params k K} (ha : A ≠ 0) : conjugates A ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr fun σ _ =>
    (map_ne_zero_iff _ (MvPolynomial.map_injective σ.toRingHom σ.injective)).mpr ha

theorem conjugates_rational (A : Params k K) :
    ∃ Q : Params k ℚ, MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) Q = conjugates A := by
  apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
  intro c hc
  obtain ⟨n,_,rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro τ
  have he : MvPolynomial.map τ.toRingEquiv.toRingHom (conjugates A) = conjugates A := by
    rw [conjugates,map_prod]
    refine Fintype.prod_equiv (permute τ) _ _ fun σ => ?_
    rw [MvPolynomial.map_map]
    rfl
  exact (MvPolynomial.coeff_map ..).symm.trans (congrArg (fun P : Params k (AlgebraicClosure ℚ) => P.coeff n) he)

theorem eval_integers {E L : Type} [Field E] [Field L] (f : E →+* L)
    (P : Params k E) (z : Fin k → ℤ) :
    MvPolynomial.eval (fun i => (z i : L)) (MvPolynomial.map f P) =
      f (MvPolynomial.eval (fun i => (z i : E)) P) := by
  suffices h : (MvPolynomial.eval (fun i => (z i : L))).comp (MvPolynomial.map f) =
      f.comp (MvPolynomial.eval (fun i => (z i : E))) from DFunLike.congr_fun h P
  apply MvPolynomial.ringHom_ext <;> intro x <;> simp

theorem conjugates_zero {A : Params k K} {Q : Params k ℚ}
    (hq : MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) Q = conjugates A)
    {z : Fin k → ℤ} (hz : MvPolynomial.eval (fun i => (z i : K)) A = 0) :
    MvPolynomial.eval (fun i => (z i : ℚ)) Q = 0 := by
  apply (map_eq_zero_iff _ (algebraMap ℚ (AlgebraicClosure ℚ)).injective).mp
  rw [← eval_integers,hq,conjugates,map_prod]
  let σ : Emb K (AlgebraicClosure ℚ) := IsAlgClosed.lift
  exact Finset.prod_eq_zero (Finset.mem_univ σ) (by rw [eval_integers,hz,map_zero])

theorem conjugates_model {A : Params k K} {Q : Params k ℚ}
    (hq : MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) Q = conjugates A) :
    ∃ s : Fin (finrank ℚ K) → Emb K ℂ,
      (∏ i, (C A).map (MvPolynomial.map (s i).toRingHom)) = complexify (C Q) := by
  let φ : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let e : Fin (finrank ℚ K) ≃ Emb K (AlgebraicClosure ℚ) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin];exact (AlgHom.card ℚ K _).symm)
  refine ⟨fun i => φ.comp (e i),?_⟩
  have h := congrArg (MvPolynomial.map φ.toRingHom) hq
  rw [MvPolynomial.map_map,show φ.toRingHom.comp (algebraMap ℚ _) = algebraMap ℚ ℂ from
    Subsingleton.elim _ _,conjugates,map_prod] at h
  simp only [complexify,map_C,h,map_prod]
  refine Fintype.prod_equiv e _ _ fun i => ?_
  rw [MvPolynomial.map_map]
  rfl

end RPH.Factor
