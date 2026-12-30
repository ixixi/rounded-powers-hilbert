module

public import RPH.OrderedChart

@[expose] public section


/-! Finite free charts for all orderings, étale on the separable locus.
The rank includes every permutation. -/
noncomputable section
open Polynomial
namespace RPH.Ordered
variable {n : ℕ} {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {p : R[X]}

theorem exists_ordering [Nontrivial R] (hm : p.Monic) (hd : p.natDegree = n) :
    ∃ (B : Type) (_ : CommRing B) (_ : Nontrivial B) (_ : Algebra R B)
      (z : Fin n → B), Represents p z ∧ Nonempty (Module.Basis (Fin n.factorial) R B) ∧
        (p.Separable → Algebra.Etale R B) := by
  induction n generalizing R with
  | zero =>
    rw [hm.natDegree_eq_zero.mp hd]
    refine ⟨R,inferInstance,inferInstance,inferInstance,Fin.elim0,⟨by simp,?_⟩,?_,fun _ => ?_⟩
    · intro B _ _ y _
      exact ⟨Algebra.ofId R B,fun i => Fin.elim0 i, fun f _ =>
        AlgHom.ext (fun x => f.commutes x)⟩
    · rw [Nat.factorial_zero]
      exact ⟨Module.Basis.singleton _ _⟩
    · infer_instance
  | succ n ih =>
    have : Nontrivial (AdjoinRoot p) :=
      ⟨_,_,AdjoinRoot.mk_ne_zero_of_natDegree_lt hm (g := 1) one_ne_zero
        (by rw [natDegree_one,hd]; omega)⟩
    have hq : (rest p).natDegree = n := by
      rw [rest,natDegree_divByMonic _ (monic_X_sub_C _),hm.natDegree_map,
        natDegree_X_sub_C,hd,Nat.add_sub_cancel]
    obtain ⟨B,_,_,_,z,hz,⟨b⟩,he⟩ := ih (rest_monic hm) hq
    let _ := ((algebraMap (AdjoinRoot p) B).comp (AdjoinRoot.of p)).toAlgebra
    have ht : IsScalarTower R (AdjoinRoot p) B := IsScalarTower.of_algebraMap_eq' rfl
    refine ⟨B,inferInstance,inferInstance,inferInstance,_,step hz,?_,?_⟩
    · let a := AdjoinRoot.powerBasis' hm
      have e : Fintype.card (Fin a.dim × Fin n.factorial) =
          Fintype.card (Fin (n+1).factorial) := by
        rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,Nat.factorial_succ]
        simp [a,hd]
      exact ⟨(a.basis.smulTower b).reindex (Fintype.equivOfCardEq e)⟩
    · intro hs
      have := root_etale hm hs
      have := he (rest_separable hs)
      exact Algebra.Etale.comp R (AdjoinRoot p) B

end RPH.Ordered
