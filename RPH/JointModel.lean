module

public import RPH.Groups
public import RPH.Regular
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

/-! A polynomial ring in the roots of a single factor and the remaining parameters. -/
noncomputable section
open Polynomial Equiv RPH.Groups
open scoped Classical
namespace RPH.Joint

variable {k d : ℕ} {K : Type} [Field K]

theorem shape {R : Type} [CommRing R] [Nontrivial R] (hd : 0 < d) (v : Fin d → R) :
    (monicFamily v).Monic ∧ (monicFamily v).natDegree = d := by
  have h : (∑ i, C (v i) * X ^ (d - (i.val+1))).natDegree < d :=
    lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := d-1) fun i _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (by omega)) (by omega)
  refine ⟨monic_X_pow_add (degree_lt_degree ?_ |>.trans_eq (degree_X_pow d)),?_⟩
  · rw [natDegree_X_pow]; exact h
  · rw [monicFamily,natDegree_add_eq_left_of_natDegree_lt,natDegree_X_pow]
    rwa [natDegree_X_pow]

theorem coeff_family {R : Type} [CommRing R] (v : Fin d → R) (i : Fin d) :
    (monicFamily v).coeff (d-(i.val+1)) = v i := by
  rw [monicFamily,coeff_add,coeff_X_pow,ite_eq_right (by omega),zero_add,finsetSum_coeff,
    Finset.sum_eq_single i]
  · rw [coeff_C_mul_X_pow,ite_eq_left rfl]
  · intro j _ h
    rw [coeff_C_mul_X_pow,ite_eq_right (by omega)]
  · simp

theorem enum_roots (s : Multiset K) (hc : s.card = d) :
    ∃ v : Fin d → K, ∏ i, (X - C (v i)) = (s.map fun x => X - C x).prod := by
  subst d
  obtain ⟨l,rfl⟩ := Quotient.exists_rep s
  change ∃ v : Fin l.length → K, ∏ i, (X - C (v i)) =
      ((l : Multiset K).map fun x => X - C x).prod
  refine ⟨l.get,?_⟩
  rw [Multiset.map_coe,Multiset.prod_coe,← List.prod_ofFn]
  conv => rhs; arg 1; arg 2; rw [← List.ofFn_get l]
  rw [List.map_ofFn]
  rfl

theorem symmetric_values [CharZero K] [IsAlgClosed K] (hd : 0 < d) (v : Fin d → K) :
    ∃ r : Fin d → K, ∀ j : Fin d,
      MvPolynomial.aeval r (MvPolynomial.esymm (Fin d) ℚ (j.val+1)) = v j := by
  have hs := IsAlgClosed.splits (monicFamily v)
  obtain ⟨hm,he⟩ := shape hd v
  obtain ⟨w,hw⟩ := enum_roots _ (hs.natDegree_eq_card_roots.symm.trans he)
  let r : Fin d → K := fun i => -w i
  have hh := congrArg (Polynomial.map (MvPolynomial.aeval r : Params d ℚ →ₐ[ℚ] K).toRingHom)
    (symmetric_family (Fintype.card_fin d))
  rw [monic_map,Polynomial.map_prod] at hh
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,Polynomial.map_add,map_X,map_C,
    MvPolynomial.aeval_X,r,map_neg,← sub_eq_add_neg] at hh
  rw [hw,← hs.eq_prod_roots_of_monic hm] at hh
  refine ⟨r,fun j => ?_⟩
  simpa only [coeff_family] using congrArg (fun p : K[X] => p.coeff (d-(j.val+1))) hh

def offset (b : Fin d → ℤ) (u : ℤ) (i : Fin d) := b i + if i.val+1=d then u else 0

def factor (hd : d ≤ k) (c b : Fin d → ℤ) : Family k ℚ :=
  monicFamily fun i : Fin d => (c i : Params k ℚ) * MvPolynomial.X (i.castLE hd) + (b i : Params k ℚ)

theorem factor_shape (hd : d ≤ k) (h : 0 < d) (c b : Fin d → ℤ) :
    (factor hd c b).Monic ∧ (factor hd c b).natDegree = d := shape h _

theorem factor_spec (hd : d ≤ k) (c b : Fin d → ℤ) (z : Fin k → ℤ) :
    specialize (factor hd c b) z = rationalFamily (fun i => c i*z (i.castLE hd) + b i) := by
  simp [specialize,factor,monic_map,rationalFamily]

def elem (hd : d ≤ k) (i : Fin d) : Params k ℚ :=
  MvPolynomial.rename (Fin.castLE hd) (MvPolynomial.esymm (Fin d) ℚ (i.val+1))

def model (hd : d ≤ k) (c b : Fin d → ℤ) : Params k ℚ →ₐ[ℚ] Params k ℚ :=
  MvPolynomial.aeval fun i : Fin k => if hi : i.val < d then
    MvPolynomial.C (c ⟨i.val,hi⟩ : ℚ)⁻¹ * (elem hd ⟨i.val,hi⟩ - (b ⟨i.val,hi⟩ : Params k ℚ))
    else MvPolynomial.X i

theorem model_first (hd : d ≤ k) (c b : Fin d → ℤ) (i : Fin d) :
    model hd c b (MvPolynomial.X (i.castLE hd)) =
      MvPolynomial.C (c i : ℚ)⁻¹ * (elem hd i - (b i : Params k ℚ)) := by
  simp [model,i.isLt]

theorem model_tail (hd : d ≤ k) (c b : Fin d → ℤ) (i : Fin k) (hi : d ≤ i.val) :
    model hd c b (MvPolynomial.X i) = MvPolynomial.X i := by
  simp [model,hi.not_gt]

theorem elem_eval [CharZero K] (hd : d ≤ k) (x : Fin k → K) (i : Fin d) :
    MvPolynomial.aeval x (elem hd i) =
      MvPolynomial.aeval (x ∘ Fin.castLE hd) (MvPolynomial.esymm (Fin d) ℚ (i.val+1)) := by
  rw [elem,MvPolynomial.aeval_rename]

theorem model_injective (hd : d ≤ k) (h : 0 < d) (c b : Fin d → ℤ) (hc : ∀ i, c i ≠ 0) :
    Function.Injective (model hd c b) := by
  intro p q hp
  apply MvPolynomial.funext
  intro y
  let L := AlgebraicClosure ℚ
  let j := algebraMap ℚ L
  obtain ⟨r,hr⟩ := symmetric_values h (fun i => (c i : L)*j (y (i.castLE hd)) + (b i : L))
  let x : Fin k → L := fun i => if hi : i.val < d then r ⟨i.val,hi⟩ else j (y i)
  have hx : x ∘ Fin.castLE hd = r := by funext i; simp [x,i.isLt]
  have hm : (MvPolynomial.aeval x).comp (model hd c b) = MvPolynomial.aeval (j ∘ y) := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases hi : i.val < d
    · let a : Fin d := ⟨i.val,hi⟩
      change ((MvPolynomial.aeval x).comp (model hd c b)) (MvPolynomial.X (a.castLE hd)) =
        MvPolynomial.aeval (j ∘ y) (MvPolynomial.X (a.castLE hd) : Params k ℚ)
      rw [AlgHom.comp_apply,model_first,map_mul,map_sub,map_intCast,MvPolynomial.aeval_C,
        elem_eval,hx,hr,MvPolynomial.aeval_X,add_sub_cancel_right,map_inv₀,map_intCast,
        ← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hc a),one_mul]
      rfl
    · rw [AlgHom.comp_apply,model_tail hd c b i (by omega),MvPolynomial.aeval_X,
        MvPolynomial.aeval_X]
      simp [x,hi]
  have hj : (MvPolynomial.aeval (j ∘ y) : Params k ℚ →ₐ[ℚ] L).toRingHom =
      j.comp (MvPolynomial.eval y) := by
    ext i
    · simp [j]
    · simp
  apply j.injective
  change (j.comp (MvPolynomial.eval y)) p = (j.comp (MvPolynomial.eval y)) q
  rw [← hj,← hm]
  exact congrArg (MvPolynomial.aeval x) hp

end RPH.Joint
