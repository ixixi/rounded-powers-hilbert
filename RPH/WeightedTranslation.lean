module

public import RPH.GenericLaurent
public import RPH.Box

@[expose] public section


/-! Polynomial changes of the affine variables over the Laurent ring. -/
noncomputable section
open RPH.Laurent RPH.GenericJet RPH.GenericTranslation RPH.GenericLaurent
open AddMonoidAlgebra
open scoped Classical
namespace RPH.WeightedTranslation
variable {s l : ℕ} {E : Type} [Field E] {T : Finset (Fin s → ℤ)}
    (q : ↥T → Fin l → E)

theorem torus_zero (E : Type) [Field E] (s l : ℕ) :
    torusMon E (s := s) l 0 = 1 := by rw [one_def]; rfl

theorem torus_mul (E : Type) [Field E] (l : ℕ) (a b : Fin s → ℤ) :
    torusMon E l (a+b) = torusMon E l a * torusMon E l b := by
  rw [torusMon,torusMon,torusMon,single_mul_single,one_mul]
  change single (exponent (a+b) 0) 1 = single (exponent (a+b) (0+0)) 1
  rw [zero_add]

theorem power_affine (E : Type) [Field E] (s : ℕ) (I : Fin l → ℕ) :
    powProduct (affineMon E s) I = single (exponent 0 I) 1 := by
  induction I using WellFounded.induction (measure size).wf with
  | h I ih =>
    by_cases hi : 0 < size I
    · obtain ⟨j,D,_,rfl⟩ := predecessor hi
      have hd : size D < size (D + Pi.single j 1) := by rw [size_add];omega
      rw [powProduct_step,ih D hd,affineMon,single_mul_single,one_mul]
      change single (exponent (0+0) (D + Pi.single j 1)) (1:E) = _
      rw [zero_add]
    · have hz : I = 0 := by
        funext i
        exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := I) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)).trans (Nat.le_of_not_gt hi))
      subst I
      simp only [powProduct,Pi.zero_apply,pow_zero,Finset.prod_const_one]
      rw [one_def]
      rfl

theorem mon_eq (E : Type) [Field E] (u : Fin s → ℤ) (I : Fin l → ℕ) :
    mon (torusMon E l) (affineMon E s) (u,I) = single (exponent u I) 1 := by
  rw [mon,power_affine,torusMon,single_mul_single,one_mul]
  change single (exponent (u+0) (0+I)) (1:E) = _
  rw [add_zero,zero_add]

theorem single_eq (u : Fin s → ℤ) (I : Fin l → ℕ) (a : E) :
    single (exponent u I) a =
    algebraMap E (RingOf E s l) a * mon (torusMon E l) (affineMon E s) (u,I) := by
  rw [mon_eq]
  change _ = single 0 a * single (exponent u I) 1
  rw [single_mul_single,zero_add,mul_one]

def forward : RingOf E s l →+* RingOf E s l :=
  evalRing (algebraMap E _) (torusMon E l)
    (shift (-q) (torusMon E l) (affineMon E s)) (torus_zero E s l) (torus_mul E l)

theorem forward_constant (a : E) : forward q (algebraMap E _ a) = algebraMap E _ a :=
  eval_constant _ _ _ _ _ _

theorem forward_torus (u : Fin s → ℤ) : forward q (torusMon E l u) = torusMon E l u :=
  eval_torus _ _ _ _ _ _

theorem forward_affine (j : Fin l) : forward q (affineMon E s j) =
    affineMon E s j + ∑ e : ↥T, q e j • torusMon E l e.val := by
  rw [forward,eval_affine,shift]
  simp only [Pi.neg_apply,neg_smul,Finset.sum_neg_distrib,sub_neg_eq_add]

theorem forward_smul (a : E) (F : RingOf E s l) : forward q (a • F) = a • forward q F := by
  rw [Algebra.smul_def,map_mul,forward_constant,Algebra.smul_def]

theorem undo_forward (F : RingOf E s l) : forward (-q) (forward q F) = F := by
  have hu (j : Fin l) : forward (-q) (forward q (affineMon E s j)) = affineMon E s j := by
    simp only [forward_affine,map_add,map_sum,forward_smul,forward_torus,Pi.neg_apply,
      neg_smul,Finset.sum_neg_distrib]
    abel
  induction F using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add x a F _ _ ih =>
    let u := ofLex (ofLex x).1
    let I := ofLex (ofLex x).2
    change forward (-q) (forward q (single (exponent u I) a + F)) = single (exponent u I) a + F
    rw [map_add,map_add,ih,single_eq]
    simp only [map_mul,forward_constant,mon,powProduct,map_prod,map_pow,forward_torus,hu]

def translate : RingOf E s l ≃ₐ[E] RingOf E s l where
  toFun := forward q
  invFun := forward (-q)
  left_inv := undo_forward q
  right_inv := by intro F; simpa only [neg_neg] using undo_forward (-q) F
  map_mul' := map_mul (forward q)
  map_add' := map_add (forward q)
  commutes' := forward_constant q

theorem translate_apply (F : RingOf E s l) : translate q F = forward q F := rfl

theorem translate_symm : (translate q).symm = translate (-q) := by ext x; rfl

theorem bound_add (w : Exponent s l →+ ℤ) (F G : RingOf E s l) (B : ℤ)
    (hf : ∀ x ∈ F.coeff.support, w x ≤ B) (hg : ∀ x ∈ G.coeff.support, w x ≤ B) :
    ∀ x ∈ (F+G).coeff.support, w x ≤ B := by
  intro x hx
  rw [coeff_add] at hx
  rcases Finset.mem_union.mp (Finsupp.support_add hx) with h|h
  · exact hf x h
  · exact hg x h

theorem bound_mul (w : Exponent s l →+ ℤ) (F G : RingOf E s l) (B C : ℤ)
    (hf : ∀ x ∈ F.coeff.support, w x ≤ B) (hg : ∀ x ∈ G.coeff.support, w x ≤ C) :
    ∀ x ∈ (F*G).coeff.support, w x ≤ B+C :=
  (product_support_iff w _ _ _).mpr (fun x hx y hy => add_le_add (hf x hx) (hg y hy))

theorem bound_single (w : Exponent s l →+ ℤ) (x : Exponent s l) (a : E)
    (B : ℤ) (h : w x ≤ B) : ∀ y ∈ (single x a).coeff.support, w y ≤ B := by
  intro y hy
  rw [coeff_single,Finsupp.mem_support_iff,Finsupp.single_apply] at hy
  by_cases he : x = y
  · exact he ▸ h
  · exact (hy (ite_eq_right he)).elim

theorem forward_facet {L : ℕ} (hL : ∀ e ∈ T, ∀ j, |e j| ≤ (L : ℤ))
    (i : Fin s) (b : Bool) (F : RingOf E s l) (B : ℤ)
    (hF : ∀ x ∈ F.coeff.support, facet L i b x ≤ B) :
    ∀ x ∈ (forward q F).coeff.support, facet L i b x ≤ B := by
  let w : Exponent s l →+ ℤ := facet L i b
  have hvar (j : Fin l) :
      ∀ x ∈ (forward q (affineMon E s j)).coeff.support, w x ≤ (L : ℤ) := by
    rw [forward_affine]
    apply bound_add
    · apply bound_single
      change (if b then (0:ℤ) else -0) + L * (∑ t, ((Pi.single j 1 : Fin l → ℕ) t : ℤ)) ≤ L
      simp [← Nat.cast_sum,Finset.sum_pi_single']
    · generalize (Finset.univ : Finset ↥T) = U
      induction U using Finset.induction_on with
      | empty => simp
      | @insert e U he ih =>
        rw [Finset.sum_insert he]
        apply bound_add _ _ _ _ _ ih
        rw [Algebra.smul_def]
        change ∀ x ∈ (single (0 : Exponent s l) (q e j) * single (exponent e.val 0) 1).coeff.support, _
        rw [single_mul_single,zero_add]
        apply bound_single
        change (if b then e.val i else - e.val i) + L * (∑ _ : Fin l, ((0 : ℕ) : ℤ)) ≤ L
        have h := abs_le.mp (hL e e.property i)
        split <;> simp <;> omega
  have hmon (u : Fin s → ℤ) (I : Fin l → ℕ) (a : E) :
      ∀ x ∈ (forward q (single (exponent u I) a)).coeff.support, w x ≤ w (exponent u I) := by
    induction I using WellFounded.induction (measure size).wf with
    | h I ih =>
      by_cases h : 0 < size I
      · obtain ⟨j,D,_,rfl⟩ := predecessor h
        have hd : size D < size (D + Pi.single j 1) := by rw [size_add];omega
        have he : exponent u (D + Pi.single j 1) =
            exponent u D + exponent 0 (Pi.single j 1) := by
          change _ = exponent (u+0) (D + Pi.single j 1)
          rw [add_zero]
        have hw : w (exponent 0 (Pi.single j 1)) = L := by
          change (if b then (0:ℤ) else -0) + L * (∑ t, ((Pi.single j 1 : Fin l → ℕ) t : ℤ)) = L
          simp [← Nat.cast_sum,Finset.sum_pi_single']
        have hm : single (exponent u (D + Pi.single j 1)) a =
            single (exponent u D) a * affineMon E s j := by
          rw [affineMon,single_mul_single,he,mul_one]
        rw [hm,map_mul,he,map_add,hw]
        exact bound_mul w _ _ _ _ (ih D hd) (hvar j)
      · have hz : I = 0 := by
          funext j
          exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := I) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ j)).trans (Nat.le_of_not_gt h))
        subst I
        have he : single (exponent u 0) a = algebraMap E _ a * torusMon E l u := by
          change _ = single 0 a * single (exponent u 0) 1
          rw [single_mul_single,zero_add,mul_one]
        rw [he,map_mul,forward_torus,forward_constant,← he]
        exact bound_single _ _ _ _ le_rfl
  have he : F = ∑ x ∈ F.coeff.support, single x (F.coeff x) := (sum_coeff_single _).symm
  rw [he,map_sum]
  generalize hU : F.coeff.support = U
  rw [hU] at hF
  clear hU
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x U hx ih =>
    rw [Finset.sum_insert hx]
    refine bound_add w _ _ _ (fun y hy => ?_) (ih (fun z hz => hF z (Finset.mem_insert_of_mem hz)))
    · exact (hmon (ofLex (ofLex x).1) (ofLex (ofLex x).2) (F.coeff x) y hy).trans
        (hF x (Finset.mem_insert_self ..))

theorem translate_facet {L : ℕ} (hL : ∀ e ∈ T, ∀ j, |e j| ≤ (L : ℤ))
    (i : Fin s) (b : Bool) (F : RingOf E s l) (B : ℤ) :
    (∀ x ∈ (translate q F).coeff.support, facet L i b x ≤ B) ↔
    ∀ x ∈ F.coeff.support, facet L i b x ≤ B := by
  refine ⟨fun h => ?_,forward_facet q hL i b F B⟩
  simpa only [undo_forward] using forward_facet (-q) hL i b (forward q F) B h

end RPH.WeightedTranslation
