module

public import RPH.SparseEuler
public import RPH.LaurentNormal

@[expose] public section


/-! Clearing the logarithmic Jacobian denominators without local coordinates. -/
noncomputable section
open scoped Classical
open RPH.Laurent AddMonoidAlgebra Finset
namespace RPH.Sparse

variable {s : ℕ} {I : Type} [Fintype I]

/-- Each row can be isolated by a linear combination that omits any specified variable. -/
def CanOmit (J : I → Fin s → R s) : Prop :=
  ∀ (a : Fin s) (j : I), ∃ (D : R s) (U : Fin s → R s), D ≠ 0 ∧
    (∀ x ∈ D.coeff.support, atIdx a x = 0) ∧
    (∀ i, ∀ x ∈ (U i).coeff.support, atIdx a x = 0) ∧
    ∀ k, (∑ i, U i * J k i) = if k = j then D else 0

theorem extract {J : I → Fin s → R s} {U : Fin s → R s} {D : R s} {j : I}
    (hu : ∀ k, (∑ i, U i * J k i) = if k = j then D else 0)
    (q : I → R s) : (∑ i, U i * ∑ k, q k * J k i) = q j * D := by
  simp only [mul_sum]
  rw [sum_comm]
  simp_rw [mul_left_comm (U _) (q _),← mul_sum, hu]
  simp

theorem unit_of_divides {g : R s} (hg : g ≠ 0)
    (h : ∀ a, ∃ D : R s, D ≠ 0 ∧ (∀ x ∈ D.coeff.support, atIdx a x = 0) ∧ g ∣ D) :
    IsUnit g := by
  obtain ⟨x,hx⟩ := Finsupp.support_nonempty_iff.mpr (fun he => hg (AddMonoidAlgebra.ext he))
  have hu (y) (hy : y ∈ g.coeff.support) : y = x := by
    apply exp_ext
    intro a
    obtain ⟨D,hD,hd,p,rfl⟩ := h a
    obtain ⟨z,hz⟩ := Finsupp.support_nonempty_iff.mpr
      (show p.coeff ≠ 0 from fun he => right_ne_zero_of_mul hD (AddMonoidAlgebra.ext he))
    have ub := (product_support_iff (weight a) g p 0).mp (fun u hu => (hd u hu).le)
    have lb := (product_support_iff (-weight a) g p 0).mp (fun u hu => by
      change -atIdx a u ≤ 0
      rw [hd _ hu,neg_zero])
    have hb (u) (h : u ∈ g.coeff.support) : atIdx a u + atIdx a z = 0 := by
      have lo : -atIdx a u + -atIdx a z ≤ 0 := lb u h z hz
      have hi : atIdx a u + atIdx a z ≤ 0 := ub u h z hz
      omega
    exact add_right_cancel ((hb _ hy).trans (hb _ hx).symm)
  have he : g = single x (g.coeff x) := by
    ext y
    rw [coeff_single,Finsupp.single_apply]
    split
    · grind
    · exact Finsupp.notMem_support_iff.mp fun h => by grind
  let z : Exponent s 0 := toLex (-((ofLex x).1),0)
  have hxz : x + z = 0 := exp_ext (fun i => show atIdx i x + -atIdx i x = 0 by simp)
  apply isUnit_iff_exists_inv.mpr
  refine ⟨single z (g.coeff x)⁻¹,?_⟩
  conv => lhs; lhs; rw [he]
  rw [single_mul_single,hxz,mul_inv_cancel₀ (Finsupp.mem_support_iff.mp hx),one_def]

theorem clear {J : I → Fin s → R s} (hc : CanOmit J) {D : R s} (hD : D ≠ 0)
    (v : Fin s → R s) (b : I → R s)
    (h : ∀ i, D * v i = ∑ j, b j * J j i) :
    ∃ q : I → R s, (∀ j, b j = D * q j) ∧ (∀ i, v i = ∑ j, q j * J j i) := by
  have := LaurentNormal.factorial ℂ s 0
  have hd (j) : D ∣ b j := by
    obtain ⟨g,p,t,hgp,htg,htp⟩ := UniqueFactorizationMonoid.exists_reduced_factors D hD (b j)
    have ht : t ≠ 0 := left_ne_zero_of_mul (htg ▸ hD : t*g ≠ 0)
    have hg : g ≠ 0 := right_ne_zero_of_mul (htg ▸ hD : t*g ≠ 0)
    have gu : IsUnit g := by
      apply unit_of_divides hg
      intro a
      obtain ⟨d,U,hd,hda,_,hu⟩ := hc a j
      refine ⟨d,hd,hda,hgp.dvd_of_dvd_mul_left ?_⟩
      refine ⟨∑ i, U i * v i,mul_left_cancel₀ ht ?_⟩
      rw [← mul_assoc,htp,← mul_assoc,htg,← extract hu b]
      simp_rw [← h, mul_left_comm (U _) D,← mul_sum]
    rw [← htg,← htp]
    exact mul_dvd_mul_left t gu.dvd
  choose q hq using hd
  refine ⟨q,hq,fun i => mul_left_cancel₀ hD ?_⟩
  rw [h,mul_sum]
  simp_rw [hq,mul_assoc]

/-- The Euler gradient belongs to the row module. -/
def System (J : I → Fin s → R s) (h : R s) (q : I → R s) : Prop :=
  ∀ i, euler i h = ∑ j, q j * J j i

theorem gradient_system {J : I → Fin s → R s} (hc : CanOmit J)
    (f : I → R s) (t : I → R s) (hf : ∀ j, grad (f j) = t j • J j)
    (h : R s) (hh : IsAlgebraic (Algebra.adjoin ℂ (Set.range f)) h) :
    ∃ q, System J h q := by
  let W := Submodule.span (R s) (Set.range J)
  have hs : ∀ x ∈ Set.range f, grad x ∈ W := by
    rintro _ ⟨j,rfl⟩
    rw [hf]
    exact W.smul_mem _ (Submodule.subset_span (Set.mem_range_self _))
  obtain ⟨D,hD,hw⟩ := grad_alg (fun _ hx => grad_adjoin hs hx) _ hh
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hw
  have e (i) : D * grad h i = ∑ j, b j * J j i := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hb.symm i
  obtain ⟨q,_,hq⟩ := clear hc hD (grad h) b e
  exact ⟨q,hq⟩

omit [Fintype I] in
theorem independent {J : I → Fin s → R s} (hc : CanOmit J) (hs : 0 < s)
    (f : I → R s) (t : I → R s) (ht : ∀ j, t j ≠ 0)
    (hf : ∀ j, grad (f j) = t j • J j) : AlgebraicIndependent ℂ f := by
  apply algebraicIndependent_of_finite_type' (algebraMap ℂ (R s)).injective
  intro S _ _ j hj hh
  obtain ⟨D,U,hD,_,_,hu⟩ := hc ⟨0,hs⟩ j
  let W : Submodule (R s) (Fin s → R s) := {
    carrier := {v | ∑ i, U i * v i = 0}
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy
      simp only [Set.mem_ofPred_eq,Pi.add_apply,mul_add,sum_add_distrib] at *
      rw [hx,hy,add_zero]
    smul_mem' := by
      intro c x hx
      simp only [Set.mem_ofPred_eq,Pi.smul_apply,smul_eq_mul] at *
      simp_rw [mul_left_comm (U _) c,← mul_sum,hx,mul_zero] }
  have hm : ∀ x ∈ f '' S, grad x ∈ W := by
    rintro _ ⟨k,hk,rfl⟩
    rw [hf]
    apply W.smul_mem
    change ∑ i, U i * J k i = 0
    rw [hu,ite_eq_right (show k ≠ j by rintro rfl; contradiction)]
  obtain ⟨b,hb,hb'⟩ := grad_alg (fun _ hx => grad_adjoin hm hx) _ hh
  rw [hf,smul_smul] at hb'
  change ∑ i, U i * (b*t j * J j i) = 0 at hb'
  simp_rw [mul_left_comm (U _) (b*t j),← mul_sum,hu] at hb'
  exact mul_ne_zero (mul_ne_zero hb (ht j)) hD hb'

end RPH.Sparse
