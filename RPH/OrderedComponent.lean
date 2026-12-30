module

public import RPH.OrderedRoot

@[expose] public section


/-! A prescribed product of lifts cuts out a union of connected
components, with the required functor of points. -/
noncomputable section
open Polynomial
namespace RPH.Ordered
variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {N : ℕ}

theorem prescribed {t : A} (ht : t ^ N = 1) (hN : IsUnit (N : A)) :
    ∃ e : A, IsIdempotentElem e ∧
      ∀ (B : Type) [CommRing B] (f : A →+* B), f e = 1 ↔ f t = 1 := by
  obtain ⟨r,hr⟩ := isUnit_iff_exists_inv.mp hN
  let e := (∑ i ∈ Finset.range N, t ^ i) * r
  have he : e * t = e := by
    rw [← sub_eq_zero, ← mul_sub_one]
    unfold e
    rw [mul_right_comm,geom_sum_mul,ht,sub_self,zero_mul]
  have hev (i : ℕ) : e * t ^ i = e := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ,← mul_assoc,ih,he]
  refine ⟨e,?_,?_⟩
  · change e * ((∑ i ∈ Finset.range N, t ^ i) * r) = e
    rw [← mul_assoc,Finset.mul_sum]
    simp only [hev,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    rw [mul_comm (N : A),mul_assoc,hr,mul_one]
  intro B _ f
  constructor
  · intro h
    simpa only [map_mul,h,one_mul] using congrArg f he
  · intro h
    unfold e
    rw [map_mul,map_sum]
    simp only [map_pow,h,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    simpa using congrArg f hr

theorem selected {t : A} (ht : t ^ N = 1) (hN : IsUnit (N : A)) :
    ∃ I : Ideal A, Algebra.Etale A (A ⧸ I) ∧ Module.Finite A (A ⧸ I) ∧
      ∀ (B : Type) [CommRing B] (f : A →+* B), I ≤ RingHom.ker f ↔ f t = 1 := by
  obtain ⟨e,he,h⟩ := prescribed ht hN
  let I : Ideal A := Ideal.span {1 - e}
  have hI : IsIdempotentElem I := by
    change I * I = I
    rw [show I = Ideal.span {1 - e} from rfl,Ideal.span_singleton_mul_span_singleton,
      he.one_sub.eq]
  refine ⟨I,⟨?_,Algebra.FinitePresentation.quotient
    (Submodule.fg_span (Set.finite_singleton (1 - e)))⟩,inferInstance,?_⟩
  · apply (Algebra.FormallyEtale.iff_of_surjective (Ideal.Quotient.mk_surjective)).mpr
    change IsIdempotentElem (RingHom.ker (Ideal.Quotient.mk I))
    rw [Ideal.mk_ker]
    exact hI
  intro B _ f
  rw [← h B f]
  simp [I,Ideal.span_le,sub_eq_zero]
  exact eq_comm

theorem product_component {ι : Type} [Fintype ι] (x : ι → A) (r : Aˣ)
    (h : ∏ i, x i ^ N = r.val ^ N) (hN : IsUnit (N : A)) :
    ∃ I : Ideal A, Algebra.Etale A (A ⧸ I) ∧ Module.Finite A (A ⧸ I) ∧
      ∀ (B : Type) [CommRing B] (f : A →+* B),
        I ≤ RingHom.ker f ↔ ∏ i, f (x i) = f r.val := by
  let t := (∏ i, x i) * (↑r⁻¹ : A)
  have ht : t ^ N = 1 := by
    unfold t
    rw [mul_pow,← Finset.prod_pow,h,← mul_pow,Units.mul_inv,one_pow]
  obtain ⟨I,he,hf,hi⟩ := selected ht hN
  refine ⟨I,he,hf,fun B _ f => ?_⟩
  rw [hi B f,← map_prod]
  have hc := congrArg f (show (↑r⁻¹ : A) * r = 1 from Units.inv_mul _)
  rw [map_mul,map_one] at hc
  unfold t
  rw [map_mul]
  constructor
  · intro e
    rw [← one_mul (f r.val),← e,mul_assoc,hc,mul_one]
  · intro e
    rw [e,mul_comm,hc]

end RPH.Ordered
