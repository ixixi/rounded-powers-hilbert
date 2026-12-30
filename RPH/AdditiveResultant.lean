module

public import RPH.ResultantEstimate
public import Mathlib.RingTheory.Polynomial.ScaleRoots

@[expose] public section


/-! The additive resultant is functorial at fixed degrees. Iteration gives
a universal polynomial for the sums of roots of the conjugate factors. -/
noncomputable section
open Polynomial
open scoped Classical
namespace RPH.Additive
variable {R S α β : Type} [CommRing R] [CommRing S] [Fintype α] [Fintype β]
variable {r d : ℕ}

def combine (m n : ℕ) (P Q : R[X]) : R[X] :=
  resultant (P.map C) ((Q.map C).comp (C X - X)) m n

theorem combine_map (m n : ℕ) (P Q : R[X]) (φ : R →+* S) :
    (combine m n P Q).map φ = combine m n (P.map φ) (Q.map φ) := by
  change mapRingHom φ (resultant _ _ m n) = _
  have h : (mapRingHom φ).comp C = C.comp φ := by ext; simp
  rw [← resultant_map_map,Polynomial.map_comp,Polynomial.map_map,Polynomial.map_map,h,
    ← Polynomial.map_map,← Polynomial.map_map,Polynomial.map_sub,map_X,map_C]
  rw [show mapRingHom φ X = X from Polynomial.map_X φ]
  rfl

def lin (x : α → R) := ∏ i, (X - C (x i))

theorem lin_degree [Nontrivial R] (x : α → R) : (lin x).natDegree = Fintype.card α := by
  rw [lin,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

theorem combine_lin [Nontrivial R] (x : α → R) (y : β → R) :
    combine (Fintype.card α) (Fintype.card β) (lin x) (lin y) =
      ∏ i, ∏ j, (X - C (x i + y j)) := by
  have h (x : α → R) : (lin x).map C = lin (C ∘ x) := by
    simp only [lin,Polynomial.map_prod,Polynomial.map_sub,map_C,map_X,Function.comp_apply]
  let g := ((lin y).map C).comp (C X - X)
  have hn : g.natDegree ≤ Fintype.card β := by
    apply natDegree_comp_le.trans
    exact (Nat.mul_le_mul (natDegree_map_le.trans (lin_degree y).le)
      ((natDegree_sub_le _ _).trans (by simp : _ ≤ 1))).trans (Nat.mul_one _).le
  change resultant ((lin x).map C) g _ _ = _
  rw [h,← lin_degree (C ∘ x)]
  unfold lin
  rw [resultant_prod_left _ _ _ _ (by simp) hn]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [natDegree_X_sub_C,resultant_X_sub_C_left _ _ _ hn]
  simp only [g,eval_comp,lin,Polynomial.map_prod,Polynomial.map_sub,map_X,map_C,eval_prod,
    eval_sub,eval_C,eval_X,Function.comp_apply,map_add,sub_add_eq_sub_sub]

def all (d : ℕ) : (r : ℕ) → (Fin r → R[X]) → R[X]
  | 0, _ => X
  | n+1, P => combine d (d^n) (P 0) (all d n (fun i => P i.succ))

theorem all_map (d r : ℕ) (P : Fin r → R[X]) (φ : R →+* S) :
    (all d r P).map φ = all d r (fun i => (P i).map φ) := by
  induction r with
  | zero => simp [all]
  | succ n ih => rw [all,all,combine_map,ih]

theorem all_lin [Nontrivial R] (x : Fin r → Fin d → R) :
    all d r (fun i => lin (x i)) = lin (fun f : Fin r → Fin d => ∑ i, x i (f i)) := by
  induction r with
  | zero => simp [all,lin]
  | succ n ih =>
    rw [all,ih (fun i => x i.succ)]
    have h := combine_lin (x 0) (fun f : Fin n → Fin d => ∑ i, x i.succ (f i))
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at h
    rw [h,lin,← Equiv.prod_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin d)),
      Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun f _ => ?_
    simp [Fin.sum_univ_succ,Fin.consEquiv]

def resize (d : ℕ) (P : R[X]) (c : R) : R[X] :=
  ∑ n ∈ Finset.range (d+1), monomial n (P.coeff n * c^(d-n))

theorem resize_map (P : R[X]) (c : R) (φ : R →+* S) :
    (resize d P c).map φ = resize d (P.map φ) (φ c) := by
  simp only [resize,Polynomial.map_sum,map_monomial,coeff_map,map_mul,map_pow]

theorem resize_eq (P : R[X]) (c : R) (h : P.natDegree = d) :
    resize d P c = P.scaleRoots c := by
  conv_rhs => rw [Polynomial.as_sum_range (P.scaleRoots c)]
  simp only [resize,natDegree_scaleRoots,coeff_scaleRoots,h]

theorem resize_lin [IsDomain R] (x : Fin d → R) (c : R) :
    resize d (lin x) c = lin (fun i => c * x i) := by
  rw [resize_eq (lin x) _ (show (lin x).natDegree = d by simp [lin_degree]),lin,lin]
  generalize (Finset.univ : Finset (Fin d)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.prod_insert h,Finset.prod_insert h,mul_scaleRoots_of_noZeroDivisors,
      X_sub_C_scaleRoots,ih,mul_comm c (x i)]

end RPH.Additive
