module

public import RPH.OrderedExistence
public import RPH.OrderedLifts

@[expose] public section


/-! Conditions on the full coefficient space and the equations for the
two successive lifts from a reciprocal pair. -/
noncomputable section
open Polynomial
namespace RPH.Ordered
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
  {s N : ℕ} {p : R[X]} {x : Fin s → A}

theorem diff_unit (h : Represents p x) (c : R) (hc : IsUnit (p.eval c)) (i) :
    IsUnit (algebraMap R A c - x i) := by
  have he := hc.map (algebraMap R A)
  rw [← eval_map_apply, h.1, eval_prod] at he
  simpa only [eval_sub,eval_X,eval_C] using IsUnit.prod_univ_iff.mp he i

theorem free_unit (h : Represents p x) (hc : IsUnit (p.eval 0)) (i) : IsUnit (x i) := by
  simpa using diff_unit h _ hc i

theorem pair_unit (h : Represents p x) (hp : IsUnit (p.eval 2)) (hn : IsUnit (p.eval (-2))) (i) :
    IsUnit (x i ^ 2 - 4) := by
  have he := (diff_unit h _ hp i).mul (diff_unit h _ hn i)
  rw [map_neg,map_ofNat] at he
  convert he using 1
  ring

def splitPair (w : R) : R[X] := X ^ 2 + (-C w * X + 1)

theorem pair_monic (w : R) : (splitPair w).Monic := by
  apply monic_X_pow_add
  compute_degree!

theorem pair_degree [Nontrivial R] (w : R) : (splitPair w).natDegree = 2 := by
  unfold splitPair
  compute_degree!

theorem pair_separable {w : R} (hw : IsUnit (w ^ 2 - 4)) : (splitPair w).Separable := by
  have hu := hw.map C
  obtain ⟨r,hr⟩ := isUnit_iff_exists_inv.mp hu
  rw [map_sub,map_pow,map_ofNat] at hr
  refine ⟨r * (-4), r * derivative (splitPair w), ?_⟩
  rw [splitPair,derivative_add,derivative_pow,derivative_add,derivative_mul,
    derivative_neg,derivative_C,derivative_one,derivative_X]
  norm_num
  rw [map_ofNat]
  linear_combination hr

theorem pair_lift_unit {z : R} {u : A} (h : aeval u (splitPair z) = 0) : IsUnit u := by
  simp only [splitPair,map_add,map_neg,map_mul,map_one,map_pow,aeval_C,aeval_X] at h
  refine isUnit_iff_exists_inv.mpr ⟨algebraMap R A z - u,?_⟩
  linear_combination -h

theorem powers [Nontrivial R] (a : Fin s → R) (ha : ∀ i, IsUnit (a i))
    (hn : 0 < N) (hN : IsUnit (N : R)) :
    ∃ (B : Type) (_ : CommRing B) (_ : Nontrivial B) (_ : Algebra R B)
      (y : Fin s → B), Kummer.Represents a N y ∧ Nonempty (Module.Basis (Fin (N^s)) R B) ∧
        Algebra.Etale R B := by
  let P := fun i => X ^ N - C (a i)
  obtain ⟨B,_,_,_,y,hy,hb,he⟩ := Lifts.exists_chart P
    (fun i => monic_X_pow_sub_C _ hn.ne') (fun _ => natDegree_X_pow_sub_C) hn
  refine ⟨B,inferInstance,inferInstance,inferInstance,y,?_,hb,
    he (fun i => separable_X_pow_sub_C_unit (ha i).unit hN)⟩
  simpa only [Kummer.Represents,Lifts.Represents,P,map_sub,map_pow,aeval_X,aeval_C,
    sub_eq_zero] using hy

end RPH.Ordered
