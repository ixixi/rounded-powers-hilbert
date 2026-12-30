module

public import RPH.JointLower

@[expose] public section

/-! Constant-term translations and separation on a diagonal. -/
noncomputable section
open Polynomial Equiv RPH.Groups
open scoped Classical
namespace RPH.Joint

variable {k d n : ℕ} {K : Type} [Field K]

theorem last_delta {R : Type} [CommRing R] (hd : 0 < d) (v w : Fin d → R) (z : R)
    (h : ∀ i, v i = w i + if i.val+1=d then z else 0) :
    monicFamily v = monicFamily w + C z := by
  let l : Fin d := ⟨d-1,by omega⟩
  simp only [monicFamily,h,map_add,add_mul,Finset.sum_add_distrib,← add_assoc]
  congr 1
  rw [Finset.sum_eq_single l]
  · simp [l,Nat.sub_add_cancel hd]
  · intro i _ hi
    rw [ite_eq_right (by intro h; apply hi; apply Fin.ext; change i.val = d-1; omega),map_zero,zero_mul]
  · simp

theorem same_good (hd : d ≤ k) (h : 0 < d) (c b : Fin d → ℤ) (hc : ∀ i, c i ≠ 0)
    (u v : ℤ) (huv : u ≠ v) (i j : Fin d) :
    Good (i.castLE hd) (j.castLE hd)
      ((factor hd c (offset b v)).map (model hd c (offset b u)).toRingHom) := by
  have he : factor hd c (offset b v) =
      factor hd c (offset b u) + C ((v-u : ℤ) : Params k ℚ) := by
    apply last_delta h
    intro a
    simp only [offset]
    split_ifs <;> push_cast <;> ring
  refine ⟨ℚ,inferInstance,inferInstance,fun _ => 0,rfl,?_⟩
  rw [he,Polynomial.map_add,factor_model hd c _ hc,elem_prod,Polynomial.map_add,
    Polynomial.map_prod,map_C,map_C]
  have hne : (-(v-u : ℤ) : ℚ) ≠ 0 := by exact_mod_cast neg_ne_zero.mpr (sub_ne_zero.mpr huv.symm)
  simpa [← sub_eq_add_neg,sub_eq_add_neg] using
    (separable_X_pow_sub_C (n := d) (-(v-u : ℤ) : ℚ) (by exact_mod_cast h.ne') hne)

theorem exists_translate [CharZero K] [IsAlgClosed K] (P : K[X]) (hp : 0 < P.natDegree) :
    ∃ z : K, (P + C z).Separable := by
  let s := P.derivative.roots.toFinset.image fun a => -(P.eval a)
  obtain ⟨z,hz⟩ := Infinite.exists_notMem_finset s
  refine ⟨z,?_⟩
  rw [separable_def,derivative_add,derivative_C,add_zero,
    isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K]
  intro a
  by_contra! h
  change eval a (P + C z) = 0 ∧ eval a P.derivative = 0 at h
  rw [eval_add,eval_C] at h
  apply hz
  apply Finset.mem_image.mpr
  refine ⟨a,Multiset.mem_toFinset.mpr ((mem_roots ?_).mpr h.2),?_⟩
  · exact fun e => hp.ne' (derivative_eq_zero.mp e)
  · exact (eq_neg_of_add_eq_zero_right h.1).symm

theorem higher_good (hd : d ≤ k) (hn : n ≤ k) (hlt : d < n)
    (c b : Fin d → ℤ) (c' b' : Fin n → ℤ) (hc' : ∀ i, c' i ≠ 0) (i j : Fin d) :
    Good (i.castLE hd) (j.castLE hd) ((factor hn c' b').map (model hd c b).toRingHom) := by
  let L := AlgebraicClosure ℚ
  let l : Fin n := ⟨n-1,by omega⟩
  have hl : (c' l : L) ≠ 0 := by exact_mod_cast hc' l
  let x : L → Fin k → L := fun t a => if a.val+1=n then t else 0
  have hx (t : L) (a : Fin d) : x t (a.castLE hd) = 0 := by
    simp only [x,Fin.val_castLE,ite_eq_right (show a.val+1 ≠ n by omega)]
  let f (t : L) := (MvPolynomial.aeval (x t)).comp (model hd c b)
  let v : L → Fin n → L := fun t a =>
    (c' a : L)*f t (MvPolynomial.X (a.castLE hn)) + b' a
  have h0 : 0 < n := by omega
  obtain ⟨z,hz⟩ := exists_translate (monicFamily (v 0)) (by rw [(shape h0 _).2]; exact h0)
  let t := z / (c' l : L)
  have hdel : monicFamily (v t) = monicFamily (v 0) + C z := by
    apply last_delta h0
    intro a
    by_cases ha : a.val+1=n
    · rw [ite_eq_left ha]
      have he : a = l := by apply Fin.ext; change a.val = n-1; omega
      subst a
      have htail : d ≤ (l.castLE hn).val := by change d ≤ n-1; omega
      simp only [v,f,AlgHom.comp_apply,model_tail hd c b _ htail,MvPolynomial.aeval_X,
        x,Fin.val_castLE,ite_eq_left ha,mul_zero,zero_add,t]
      rw [mul_div_cancel₀ _ hl,add_comm]
    rw [ite_eq_right ha,add_zero]
    suffices f t (MvPolynomial.X (a.castLE hn)) = f 0 (MvPolynomial.X (a.castLE hn)) by
      simp only [v,this]
    by_cases h : a.val < d
    · let p : Fin d := ⟨a.val,h⟩
      change f t (MvPolynomial.X (p.castLE hd)) = f 0 (MvPolynomial.X (p.castLE hd))
      have he : x t ∘ Fin.castLE hd = x 0 ∘ Fin.castLE hd :=
        _root_.funext fun w => (hx t w).trans (hx 0 w).symm
      simp only [f,AlgHom.comp_apply,model_first,map_mul,map_sub,map_intCast,
        MvPolynomial.aeval_C,elem_eval,he]
    · have htail : d ≤ (a.castLE hn).val := Nat.le_of_not_gt h
      simp only [f,AlgHom.comp_apply,model_tail hd c b _ htail,MvPolynomial.aeval_X,
        x,Fin.val_castLE,ite_eq_right ha]
  refine ⟨L,inferInstance,inferInstance,x t,(hx t i).trans (hx t j).symm,?_⟩
  rw [factor,map_map,monic_map]
  simp only [map_add,map_mul,map_intCast]
  rw [← hdel] at hz
  exact hz

end RPH.Joint
