module

public import RPH.SparseCurl
public import RPH.SparseWidth

@[expose] public section


/-! Integration of the highest row and induction on its width. -/
noncomputable section
open scoped Classical
open RPH.Laurent AddMonoidAlgebra Finset
namespace RPH.Sparse

variable {s : ℕ} {I : Type} [Fintype I] {J : I → Fin s → R s}
variable {E : I → ℕ} {n : ℕ} {h g f : R s} {q r : I → R s}

def Cut (J : I → Fin s → R s) (E : I → ℕ) (n : ℕ) (h : R s) :=
  ∃ q, System J h q ∧ ∀ k, n < E k → q k = 0

theorem System.add (hp : System J h q) (hr : System J g r) : System J (h+g) (q+r) := by
  intro i
  simp only [map_add,hp i,hr i,Pi.add_apply,add_mul,sum_add_distrib]

theorem System.sub (hp : System J h q) (hr : System J g r) : System J (h-g) (q-r) := by
  intro i
  simp only [map_sub,hp i,hr i,Pi.sub_apply,sub_mul,sum_sub_distrib]

/-- Polynomials in the last row, with coefficients annihilated by its partial. -/
inductive Terms (J : I → Fin s → R s) (E : I → ℕ) (n : ℕ) (f : R s) : R s → Prop
  | add {a b} : Terms J E n f a → Terms J E n f b → Terms J E n f (a+b)
  | mon {u} : Cut J E n u → ∀ (c : ℂ) (m : ℕ),
      Terms J E n f (algebraMap ℂ (R s) c * f^m * u)

theorem Cut.terms (hh : Cut J E n h) (f : R s) : Terms J E n f h := by
  simpa only [map_one,pow_zero,mul_one,one_mul] using Terms.mon (f := f) hh 1 0

theorem Terms.mem (ht : Terms J E n f h) (T : Subalgebra ℂ (R s)) (hf : f ∈ T)
    (hc : ∀ g, Cut J E n g → g ∈ T) : h ∈ T := by
  induction ht with
  | add _ _ hx hy => exact T.add_mem hx hy
  | mon hu c m => exact T.mul_mem (T.mul_mem (T.algebraMap_mem _) (T.pow_mem hf _)) (hc _ hu)

theorem euler_pow_succ (i : Fin s) (f : R s) (m : ℕ) :
    euler i (f^(m+1)) = algebraMap ℂ (R s) (m+1) * f^m * euler i f := by
  induction m with
  | zero => simp only [pow_one,pow_zero,Nat.cast_zero,zero_add,map_one,mul_one,one_mul]
  | succ m ih =>
    rw [pow_succ f (m+1),euler_mul,ih,pow_succ]
    push_cast
    ring

theorem Terms.primitive {j : I} (hj : E j = n+1) (hf : ∀ i, euler i f = J j i)
    (ht : Terms J E n f h) :
    ∃ p q, Terms J E n f p ∧ System J p q ∧ q j = h ∧ ∀ k, n+1 < E k → q k = 0 := by
  induction ht with
  | add _ _ hx hy =>
    obtain ⟨p,q,hp,hq,hj',he⟩ := hx
    obtain ⟨r,t,hr,ht,hj'',he'⟩ := hy
    exact ⟨p+r,q+t,hp.add hr,hq.add ht,by rw [Pi.add_apply,hj',hj''],
      fun k hk => by rw [Pi.add_apply,he k hk,he' k hk,add_zero]⟩
  | @mon u hu c m =>
    obtain ⟨q,hq,he⟩ := hu
    let C := algebraMap ℂ (R s)
    let b := c / ((m : ℂ)+1)
    let w := C c * f^m * u
    let d := C b * f^(m+1)
    let x (k : I) := d * q k + if k = j then w else 0
    have hc : C b * C (m+1) = C c := by
      unfold b
      rw [← map_mul,div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero m)]
    refine ⟨d * u,x,Terms.mon ⟨q,hq,he⟩ b (m+1),?_,?_,?_⟩
    · intro i
      have hd : euler i d = C c * f^m * J j i := by
        unfold d C
        rw [euler_mul,euler_const,mul_zero,add_zero,euler_pow_succ,hf,← mul_assoc,← mul_assoc,hc]
      rw [euler_mul,hd,hq i]
      simp only [x,add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,
        mul_sum,mul_assoc]
      unfold w
      ring
    · simp [x,he j (by omega),w,C]
    · intro k hk
      have hne : k ≠ j := by rintro rfl; omega
      simp [x,he k (by omega),hne]

theorem terms_of_box {h : R s} (E : I → ℕ) (A B : I → Fin s → ℂ) (hi : Function.Injective E)
    (ha : ∀ j i, A j i ≠ 0) (ho : CanOmit (jac E A B)) (hc : ClosedRows (jac E A B))
    (a : Fin s) (j : I) (hj : E j = n+1) (hf : ∀ i, euler i f = jac E A B j i)
    (l u : ℤ) (hl : Bdd (-weight a) l h) (hu : Bdd (weight a) u h)
    (H : Cut (jac E A B) E (n+1) h) : Terms (jac E A B) E n f h := by
  by_cases h₀ : h = 0
  · subst h
    exact Cut.terms ⟨0,fun i => by simp,fun _ _ => rfl⟩ f
  obtain ⟨x,hx⟩ := Finsupp.support_nonempty_iff.mpr
    (show h.coeff ≠ 0 from fun he => h₀ (AddMonoidAlgebra.ext he))
  have h₁ : -weight a x ≤ l := hl x hx
  have h₂ := hu x hx
  obtain ⟨q,hq,he⟩ := H
  obtain ⟨r,hr,hr'⟩ := hq.partial hc ho a j
  have hlo : Bdd (-weight a) l (q j) :=
    hq.bdd ho a (fun x hx => show -atIdx a x = 0 by rw [hx,neg_zero]) hl j
  have hup := strict_drop E A B hi ha ho hq a j (by omega)
    (fun k hk => he k (by omega)) hu
  have HT := terms_of_box E A B hi ha ho hc a j hj hf l (u-1) hlo hup
    ⟨r,hr,fun k hk => hr' k (he k hk)⟩
  obtain ⟨p,t,hp,ht,hj',he'⟩ := HT.primitive hj hf
  have hsub : Cut (jac E A B) E n (h-p) := by
    refine ⟨q-t,hq.sub ht,fun k hk => ?_⟩
    rw [Pi.sub_apply]
    by_cases heq : E k = E j
    · rw [hi heq,hj',sub_self]
    · rw [he k (by omega),he' k (by omega),sub_zero]
  simpa using (hsub.terms f).add hp
termination_by (l+u+1).toNat
decreasing_by omega

theorem terms_of (E : I → ℕ) (A B : I → Fin s → ℂ) (hi : Function.Injective E)
    (ha : ∀ j i, A j i ≠ 0) (ho : CanOmit (jac E A B)) (hc : ClosedRows (jac E A B))
    (a : Fin s) (j : I) (hj : E j = n+1) (hf : ∀ i, euler i f = jac E A B j i)
    (H : Cut (jac E A B) E (n+1) h) : Terms (jac E A B) E n f h := by
  obtain ⟨u,hu⟩ := (h.coeff.support.finite_toSet.image (weight a)).bddAbove
  obtain ⟨l,hl⟩ := (h.coeff.support.finite_toSet.image (-weight a)).bddAbove
  exact terms_of_box E A B hi ha ho hc a j hj hf l u (fun x hx => hl ⟨x,hx,rfl⟩)
    (fun x hx => hu ⟨x,hx,rfl⟩) H

end RPH.Sparse
