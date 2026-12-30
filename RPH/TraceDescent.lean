module

public import RPH.IntegralLift

@[expose] public section


/-! Descent of the trace polynomial to rational polynomial coefficients,
and lifting through the same specialization for all embeddings. -/
noncomputable section
open Polynomial Module
open scoped Classical
namespace RPH.Conjugate
variable {k : ℕ} {K L : Type} [Field K] [NumberField K] [Field L] [CharZero L]
    [Algebra (Params k ℚ) L] [IsScalarTower ℚ (Params k ℚ) L]

omit [CharZero L] [IsScalarTower ℚ (Params k ℚ) L] in
theorem out_comp : (out k L).comp (algebraMap (Params k ℚ) _) = algebraMap _ _ := rfl

theorem product_integral {F : Family k K} (hm : F.Monic)
    [Fintype (Tuples F (point k L))] (c : K) (n : ℕ) :
    IsIntegral (Params k ℚ) ((product F (point k L) c).coeff n) := by
  let v (x : Tuples F (point k L)) : Integers k L :=
    ∑ σ, constant k σ c * ⟨x.val σ,integral_root hm σ (x.property σ)⟩
  let Q := ∏ x, (X - C (v x))
  have h : Q.map (out k L) = product F (point k L) c := by
    unfold Q product
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [Polynomial.map_sub, map_X,map_C]
    simp only [v,value,map_sum,map_mul]
    rfl
  rw [← h,coeff_map]
  exact (Q.coeff n).property

theorem rational_product [Algebra (Functions k ℚ) L]
    [IsScalarTower (Params k ℚ) (Functions k ℚ) L] [IsGalois (Functions k ℚ) L]
    {F : Family k K} (hm : F.Monic) [Fintype (Tuples F (point k L))] (c : K) :
    ∃ Q : Family k ℚ, Q.map (algebraMap _ L) = product F (point k L) c := by
  rw [← mem_lifts,lifts_iff_coeff_lifts]
  intro n
  have hf (τ : L ≃ₐ[Functions k ℚ] L) :
      τ ((product F (point k L) c).coeff n) = (product F (point k L) c).coeff n := by
    have hw (i : Fin k) : τ.restrictScalars ℚ (point k L i) = point k L i := by
      unfold point
      rw [IsScalarTower.algebraMap_eq (Params k ℚ) (Functions k ℚ) L]
      exact τ.commutes _
    have h := product_fixed (F := F) c _ hw
    have he := congrArg (fun P : L[X] => P.coeff n) h
    simp only [coeff_map] at he
    exact he
  obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr hf
  have hi := product_integral (L := L) hm c n
  rw [← ha] at hi
  let : NormalizedGCDMonoid (Params k ℚ) := Classical.arbitrary _
  obtain ⟨A,hA⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hi.tower_bot
    (algebraMap (Functions k ℚ) L).injective)
  exact ⟨A,by rw [IsScalarTower.algebraMap_eq (Params k ℚ) (Functions k ℚ) L,
    RingHom.comp_apply,hA,ha]⟩

theorem trace_specialization [IsAlgClosed L] [FaithfulSMul (Params k ℚ) L]
    {F : Family k K} (hm : F.Monic) [Fintype (Tuples F (point k L))] {c : K}
    {Q : Family k ℚ} (hq : Q.map (algebraMap _ L) = product F (point k L) c)
    {z : Fin k → ℤ} {y : K} (hy : (specialize F z).IsRoot y) :
    (specialize Q z).IsRoot (Algebra.trace ℚ K (c*y)) := by
  let f := MvPolynomial.eval (fun i => (z i : ℚ))
  have : FaithfulSMul (Params k ℚ) (Integers k L) := by
    apply (faithfulSMul_iff_algebraMap_injective _ _).mpr
    intro a b hab
    exact FaithfulSMul.algebraMap_injective (Params k ℚ) L (congrArg Subtype.val hab)
  obtain ⟨φ,hφ⟩ := Ordering.extend_eval (B := Integers k L) f MvPolynomial.C
    (fun x => MvPolynomial.eval_C x)
  obtain ⟨v,hv,he⟩ := lift_tuple hm hy φ hφ
  let r : Integers k L := ∑ σ, constant k σ c * v σ
  have hr : (Q.map (algebraMap _ (Integers k L))).IsRoot r := by
    apply (map_eq_zero_iff (out k L) Subtype.val_injective).mp
    rw [← eval₂_at_apply,← eval_map,Polynomial.map_map,out_comp,hq]
    apply (product_root ..).mpr
    refine ⟨⟨_,hv⟩,?_⟩
    simp only [r,map_sum,map_mul]
    rfl
  let q := Algebra.trace ℚ K (c*y)
  have ht : (∑ σ : Emb K L, constant k σ (c*y)) =
      algebraMap _ (Integers k L) (MvPolynomial.C q : Params k ℚ) := by
    apply (show Function.Injective (out k L) from Subtype.val_injective)
    rw [map_sum,← RingHom.comp_apply,out_comp]
    change (∑ σ : Emb K L, σ (c*y)) = _
    rw [← trace_eq_sum_embeddings L]
    exact DFunLike.congr_fun (Subsingleton.elim (algebraMap ℚ L)
      ((algebraMap (Params k ℚ) L).comp MvPolynomial.C)) q
  have her : φ r = algebraMap ℚ (AlgebraicClosure ℚ) q := by
    have h' : φ r = φ (∑ σ : Emb K L, constant k σ (c*y)) := by
      simp only [r,map_sum,map_mul,he]
    rw [h',ht,← RingHom.comp_apply,hφ,RingHom.comp_apply]
    simp [f]
  have hz := hr.map (f := φ)
  rw [Polynomial.map_map,hφ,← Polynomial.map_map,her,IsRoot.def,eval_map,eval₂_at_apply] at hz
  exact (map_eq_zero_iff _ (algebraMap ℚ (AlgebraicClosure ℚ)).injective).mp hz

end RPH.Conjugate
