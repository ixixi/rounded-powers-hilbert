module

public import RPH.SparseMixedSystem
public import RPH.SparseEnough

@[expose] public section


/-! Saturation of the logarithmic row module by reduction at every
prime divisor and induction on the common denominator. -/
noncomputable section
open scoped Classical
open RPH.Laurent Finset
namespace RPH.Sparse

variable {s d : ℕ} {J : Fin d → Fin s → R s}

/-- At a prime divisor, the reduced rows remain independent. -/
theorem Robust.prime_dvd (hr : Robust J) {p : R s} (hp : Prime p) (b : Fin d → R s)
    (h : ∀ i, p ∣ ∑ j, b j * J j i) : ∀ j, p ∣ b j := by
  let : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let A := (R s) ⧸ Ideal.span {p}
  let K := FractionRing A
  let φ : R s →ₐ[ℂ] K := (IsScalarTower.toAlgHom ℂ A K).comp (Ideal.Quotient.mkₐ ℂ _)
  have he (x : R s) : φ x = 0 ↔ p ∣ x := by
    change algebraMap A K (Ideal.Quotient.mk _ x) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective A K),
      Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  have hz (i) : ∑ j, φ (b j) * φ (J j i) = 0 := by
    simpa only [map_sum,map_mul] using (he _).mpr (h i)
  exact fun j => (he _).mp (hr K φ (enough_prime p hp) (fun j => φ (b j)) hz j)

theorem Robust.clear (hr : Robust J) {D : R s} (hD : D ≠ 0)
    (v : Fin s → R s) (b : Fin d → R s)
    (h : ∀ i, D * v i = ∑ j, b j * J j i) :
    ∃ q : Fin d → R s, (∀ j, b j = D * q j) ∧ (∀ i, v i = ∑ j, q j * J j i) := by
  have := LaurentNormal.factorial ℂ s 0
  induction D using UniqueFactorizationMonoid.induction_on_prime generalizing b with
  | h₁ => exact False.elim (hD rfl)
  | h₂ D hu =>
    have hd (j) : D ∣ b j := hu.dvd
    choose q hq using hd
    refine ⟨q,hq,fun i => mul_left_cancel₀ hD ?_⟩
    rw [h,mul_sum]
    simp_rw [hq,mul_assoc]
  | h₃ D p hD' hp ih =>
    have hd := hr.prime_dvd hp b (fun i => by rw [← h,mul_assoc]; exact dvd_mul_right _ _)
    choose c hc using hd
    have hc' (i) : D * v i = ∑ j, c j * J j i := by
      apply mul_left_cancel₀ hp.ne_zero
      rw [← mul_assoc,h,mul_sum]
      simp_rw [hc,mul_assoc]
    obtain ⟨q,hq,hq'⟩ := ih hD' c hc'
    exact ⟨q,fun j => by rw [hc,hq,mul_assoc],hq'⟩

theorem Robust.system (hr : Robust J) (f : Fin d → R s) (hf : ∀ j, grad (f j) = J j)
    (h : R s) (hh : IsAlgebraic (Algebra.adjoin ℂ (Set.range f)) h) :
    ∃ q, System J h q := by
  let W := Submodule.span (R s) (Set.range J)
  have hs : ∀ x ∈ Set.range f, grad x ∈ W := by
    rintro _ ⟨j,rfl⟩
    rw [hf]
    exact Submodule.subset_span (Set.mem_range_self _)
  obtain ⟨D,hD,hw⟩ := grad_alg (fun _ hx => grad_adjoin hs hx) _ hh
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hw
  have e (i) : D * grad h i = ∑ j, b j * J j i := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hb.symm i
  obtain ⟨q,_,hq⟩ := hr.clear hD (grad h) b e
  exact ⟨q,hq⟩

end RPH.Sparse
