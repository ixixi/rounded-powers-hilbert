module

public import RPH.SparseShape
public import RPH.SparseTorusEquiv

@[expose] public section


/-! Transfer the Laurent-ring conclusion for a separated family to its
function field, in both the free and product-one coordinates. -/
noncomputable section
open scoped Classical
open RPH.Laurent AddMonoidAlgebra Finset
namespace RPH.Sparse
open FreeClosure Coordinate
variable {s d J : ℕ}

def fieldMap (s : ℕ) : R s →ₐ[ℂ] F s := (emb s).comp (chartMap s)

theorem field_regular (f : Fin d → R s) (ha : AlgebraicIndependent ℂ f)
    (hc : ∀ h : R s, IsAlgebraic (Algebra.adjoin ℂ (Set.range f)) h →
      h ∈ Algebra.adjoin ℂ (Set.range f)) :
    RegularMap (fieldMap s ∘ f) := by
  have ht : Function.Injective (chartMap s) := (torusEquiv s).injective
  have hy := ha.map' ht
  have := FreeClosure.normal s
  change RegularMap (emb s ∘ (chartMap s ∘ f))
  refine ⟨hy.map' (emb_inj s),fraction_descent _ hy ?_ _ rfl⟩
  intro z hz
  obtain ⟨x,rfl⟩ := (show Function.Surjective (chartMap s) from (torusEquiv s).surjective) z
  have hx := hc x ((over_iff ha).mp (over_of_map _ ht hz))
  rw [Algebra.adjoin_range_eq_range_aeval] at hx
  obtain ⟨q,hq⟩ := hx
  change MvPolynomial.aeval f q = x at hq
  exact ⟨q, by rw [← mapped_eval,AlgHom.comp_apply,hq]⟩

theorem field_vec (u : Fin s → ℤ) (m : ℤ) (c : ℂ) :
    fieldMap s (vecMon u m c) =
      algebraMap ℂ (F s) c * (∏ i, coord i ^ u i) ^ m := by
  rw [fieldMap, AlgHom.comp_apply, vecMon, chart_single,map_mul,AlgHom.commutes]
  congr 1
  change (↑(push (emb s) (∏ i, Y i ^ (m • u) i)) : F s) = _
  change (Units.coeHom (F s)) (push (emb s) (∏ i, Y i ^ (m • u) i)) = _
  rw [map_prod,map_prod,← prod_zpow]
  apply prod_congr rfl
  intro i _
  change (↑(push (emb s) (Y i ^ (m • u) i)) : F s) = _
  rw [Pi.smul_apply, zsmul_eq_mul, mul_comm, map_zpow, Units.val_zpow_eq_zpow_val,
    push_val,emb_Y,zpow_mul]
  simp

theorem field_standard (i : Fin s) : (∏ a, coord a ^ standard i a) = coord i := by
  rw [prod_eq_single i]
  · simp [standard]
  · intro j _ hj
    simp [standard,hj]
  · simp

theorem field_fixed (i : Fin s ⊕ Unit) :
    (∏ a, coord a ^ fixedShape i a) =
      Sum.elim coord (fun _ => (∏ a : Fin s, coord a)⁻¹) i := by
  cases i with
  | inl i => exact field_standard i
  | inr i => simp [fixedShape, prod_inv_distrib]

theorem field_mixed_rows (N : ℕ) (A B : Fin J → Fin s → Fin d → ℂ) :
    fieldMap s ∘ splitRows standard N A B =
      fun a => ∑ i, ∑ j, (algebraMap ℂ (F s) (A j i a) * coord i ^ (N*(j.val+1)) +
        algebraMap ℂ (F s) (B j i a) * (coord i)⁻¹ ^ (N*(j.val+1))) := by
  funext a
  simp only [Function.comp_apply,splitRows,map_sum,map_add,field_vec,field_standard,
    zpow_neg,zpow_natCast,inv_pow]

theorem field_fixed_rows (N : ℕ) (A : Fin J → (Fin s ⊕ Unit) → Fin d → ℂ) :
    fieldMap s ∘ splitRows fixedShape N A 0 =
      fun a => ∑ i, ∑ j, algebraMap ℂ (F s) (A j i a) *
        Sum.elim coord (fun _ => (∏ i : Fin s, coord i)⁻¹) i ^ (N*(j.val+1)) := by
  funext a
  simp only [Function.comp_apply,splitRows,map_sum,map_add,field_vec,field_fixed,
    zpow_natCast,Pi.zero_apply,map_zero,zero_mul,add_zero]

end RPH.Sparse
