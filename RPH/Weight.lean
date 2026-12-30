module

public import RPH.Laurent

@[expose] public section


/-! Rigidity from the top and first translated coefficient bounds.
All torus exponents, including the affine-degree-zero case, are retained. -/
noncomputable section
open AddMonoidAlgebra
namespace RPH.Laurent
variable {s l : ℕ} {E ν : Type} [Field E] [Fintype ν]

def exponent (u : Fin s → ℤ) (I : Fin l → ℕ) : Exponent s l := toLex (toLex u,toLex I)

def term (F : RingOf E s l) (u : Fin s → ℤ) (I : Fin l → ℕ) : E :=
  F.coeff (exponent u I)

def grad (F : RingOf E s l) (u : Fin s → ℤ) (I : Fin l → ℕ) : (Fin l → E) →ₗ[E] E :=
  ∑ i, (((I i : E)+1) * term F u (I + Pi.single i 1)) • LinearMap.proj i

theorem grad_entry (F : RingOf E s l) (u : Fin s → ℤ) (I : Fin l → ℕ)
    (i : Fin l) : grad F u I (Pi.single i 1) =
      ((I i : E)+1) * term F u (I + Pi.single i 1) := by
  rw [grad,LinearMap.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

theorem grad_nonzero [CharZero E] {F : RingOf E s l} {u : Fin s → ℤ} {I : Fin l → ℕ}
    (h : term F u I ≠ 0) (hd : 0 < ∑ i, I i) :
    ∃ J : Fin l → ℕ, (∑ i, J i) + 1 = (∑ i, I i) ∧ grad F u J ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, 0 < I i := by
    by_contra! hn
    simp [fun i => Nat.eq_zero_of_le_zero (hn i)] at hd
  let J := I - Pi.single i 1
  have he : J + Pi.single i 1 = I := by
    funext j
    by_cases hji : j = i
    · subst j
      simp [J,Nat.sub_add_cancel hi]
    · simp [J,hji]
  have hsum := congrArg (fun J : Fin l → ℕ => ∑ i, J i) he
  simp only [Pi.add_apply,Finset.sum_add_distrib,Finset.sum_pi_single',Finset.mem_univ,
    ite_true] at hsum
  refine ⟨J,hsum,?_⟩
  intro hz
  have ha := grad_entry F u J i
  rw [he,hz,LinearMap.zero_apply] at ha
  exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero (J i)) h ha.symm

theorem monomial_unit {F : RingOf E s l} {u : Fin s → ℤ}
    (hn : term F u 0 ≠ 0)
    (hm : ∀ v I, term F v I ≠ 0 → v = u ∧ I = 0) : IsUnit F := by
  have h : F = single (exponent u 0) (term F u 0) := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro a
    rw [coeff_single,Finsupp.single_apply]
    by_cases he : exponent u 0 = a
    · subst a
      rw [ite_eq_left rfl]
      rfl
    rw [ite_eq_right he]
    by_contra hn'
    let v := ofLex (ofLex a).1
    let I := ofLex (ofLex a).2
    obtain ⟨hv,hI⟩ := hm v I hn'
    apply he
    rw [← hv,← hI]
    rfl
  rw [h,isUnit_iff_exists_inv]
  refine ⟨single (exponent (-u) 0) (term F u 0)⁻¹, ?_⟩
  rw [single_mul_single, mul_inv_cancel₀ hn, one_def]
  congr 1
  change exponent (u + -u) (0+0) = 0
  rw [add_neg_cancel,add_zero]
  rfl

/-- The assumptions on θ are only the bounds on the top two layers of
the translated polynomials. The shift support A is a finite set. -/
theorem weight_rigidity [CharZero E] {F : RingOf E s l}
    (w : ν → (Fin s → ℤ) →+ ℝ) (θ : ν → ℝ)
    (A : Finset (Fin s → ℤ)) (p : ν → ↥A → Fin l → E)
    (hprod : ∀ u, ∑ v, w v u = 0)
    (hsep : ∀ u u', (∀ v, w v u = w v u') → u = u')
    (hspan : Submodule.span E {y | ∃ (a : ↥A) (v v' : ν),
      0 < w v a ∧ 0 < w v' a ∧ y = p v a - p v' a} = ⊤)
    {d : ℕ} (hd : ∀ u I, term F u I ≠ 0 → (∑ i, I i) ≤ d)
    {t : Fin s → ℤ} {J : Fin l → ℕ} (ht : term F t J ≠ 0) (hJ : (∑ i,J i) = d)
    (htop : ∀ u I, (∑ i, I i) = d → term F u I ≠ 0 → ∀ v, w v u ≤ θ v)
    (hnext : ∀ u I, (∑ i, I i) + 1 = d → ∀ v,
      term F u I + ∑ a : ↥A, grad F (u - a.val) I (p v a) ≠ 0 → w v u ≤ θ v) :
    0 ≤ ∑ v, θ v ∧ ((∑ v, θ v) = 0 → IsUnit F) := by
  have hle := htop t J hJ ht
  refine ⟨(hprod t).symm.le.trans (Finset.sum_le_sum fun v _ => hle v), ?_⟩
  intro hz
  have heq (u I) (hi : (∑ i, I i) = d) (hu : term F u I ≠ 0) :
      (fun v => w v u) = θ :=
    balanced_eq (htop u I hi hu) (hprod u) hz
  have htu (u I) (hi : (∑ i, I i) = d) (hu : term F u I ≠ 0) : u = t :=
    hsep _ _ (fun v => congrFun ((heq u I hi hu).trans (heq t J hJ ht).symm) v)
  have hd0 : d = 0 := by
    by_contra hpos
    obtain ⟨I,hI,hi⟩ := grad_nonzero ht (by omega)
    apply hi
    apply gradient_zero p (fun v a => 0 < w v a.val) hspan _
      (fun a => term F (t + a.val) I)
    intro a v hav
    by_contra hbad
    have hu := hnext (t + a.val) I (hI.trans hJ) v
    have hs : (∑ b : ↥A, grad F (t + a.val - b.val) I (p v b)) = grad F t I (p v a) := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba
        have hg : grad F (t + a.val - b.val) I = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          have hn : term F (t + a.val - b.val) (I + Pi.single i 1) = 0 := by
            by_contra hne
            have hei := htu (t + a.val - b.val) (I + Pi.single i 1) (by simp [Finset.sum_add_distrib,Finset.sum_pi_single',hI,hJ]) hne
            exact hba (Subtype.ext (add_left_cancel (sub_eq_iff_eq_add.mp hei)).symm)
          rw [hn,mul_zero,zero_smul]
        rw [hg,LinearMap.zero_apply]
      · simp
    rw [hs] at hu
    have h := hu hbad
    rw [map_add, ← heq t J hJ ht] at h
    exact (not_le_of_gt (lt_add_of_pos_right _ hav)) h
  have zeroI (u I) (hu : term F u I ≠ 0) : I = 0 := by
    have hj := hd _ _ hu
    rw [hd0] at hj
    exact funext fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
      (Nat.eq_zero_of_le_zero hj) i (Finset.mem_univ _)
  apply monomial_unit (u := t)
  · rwa [← zeroI _ _ ht]
  · intro u I hu
    exact ⟨htu u I (by rw [zeroI _ _ hu,hd0];simp) hu, zeroI _ _ hu⟩

end RPH.Laurent
