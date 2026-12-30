module

public import RPH.OrderedFamilyEquations

@[expose] public section


/-! Iterating the finite free étale algebras, with all orderings and
independent lifts. No field or algebraic closure is needed here. -/
noncomputable section
open Polynomial
namespace RPH.Ordered.Family
variable {s N k : ℕ} {R A T : Type} [CommRing R] [CommRing A] [CommRing T]
  [Algebra R A] {p : R[X]}

theorem tower_basis [Algebra A T] [Algebra R T] [IsScalarTower R A T]
    {m n : ℕ} (b : Module.Basis (Fin m) R A) (c : Module.Basis (Fin n) A T) :
    Nonempty (Module.Basis (Fin (m * n)) R T) :=
  ⟨(b.smulTower c).reindex (Fintype.equivOfCardEq (by simp))⟩

theorem power_chart [Nontrivial A] [Algebra.Etale R A] {x : Fin s → A} {F : Rule R s}
    (hx : Models F x) (b : Module.Basis (Fin k) R A) (hu : ∀ i, IsUnit (x i))
    (hn : 0 < N) (hN : IsUnit (N : R)) :
    ∃ (B : Type) (_ : CommRing B) (_ : Nontrivial B) (_ : Algebra R B)
      (y : Fin s → B), Models (fun φ z => F φ (fun i => z i ^ N)) y ∧
      Nonempty (Module.Basis (Fin (k * N ^ s)) R B) ∧ Algebra.Etale R B := by
  obtain ⟨B,_,_,_,y,hy,⟨c⟩,he⟩ := powers x hu hn (by simpa using hN.map (algebraMap R A))
  let _ := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  refine ⟨B,inferInstance,inferInstance,inferInstance,y,?_,tower_basis b c,Algebra.Etale.comp R A B⟩
  exact (hx.compose (power hy) (power_unique N)).congr (fun _ _ φ z => follows_power φ z)

theorem free [Nontrivial R] (hm : p.Monic) (hd : p.natDegree = s) (hs : p.Separable)
    (hc : IsUnit (p.eval 0)) (hn : 0 < N) (hN : IsUnit (N : R)) :
    ∃ (B : Type) (_ : CommRing B) (_ : Nontrivial B) (_ : Algebra R B)
      (y : Fin s → B), Models (Free p s N) y ∧
      Nonempty (Module.Basis (Fin (s.factorial * N ^ s)) R B) ∧ Algebra.Etale R B := by
  obtain ⟨A,_,_,_,x,hx,⟨b⟩,he⟩ := exists_ordering hm hd
  have := he hs
  exact power_chart (ordering hx) b (free_unit hx hc) hn hN

theorem pair [Nontrivial R] (hm : p.Monic) (hd : p.natDegree = s) (hs : p.Separable)
    (hp : IsUnit (p.eval 2)) (hm' : IsUnit (p.eval (-2))) (hn : 0 < N)
    (hN : IsUnit (N : R)) :
    ∃ (B : Type) (_ : CommRing B) (_ : Nontrivial B) (_ : Algebra R B)
      (y : Fin s → B), Models (Pair p s N) y ∧
      Nonempty (Module.Basis (Fin (s.factorial * 2 ^ s * N ^ s)) R B) ∧ Algebra.Etale R B := by
  obtain ⟨A,_,_,_,x,hx,⟨b⟩,he⟩ := exists_ordering hm hd
  have := he hs
  obtain ⟨T,_,_,_,u,hu,⟨c⟩,het⟩ := Lifts.exists_chart (fun i => splitPair (x i))
    (fun _ => pair_monic _) (fun _ => pair_degree _) (by decide : 0 < 2)
  let _ := ((algebraMap A T).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A T := IsScalarTower.of_algebraMap_eq' rfl
  have := het (fun i => pair_separable (pair_unit hx hp hm' i))
  have := Algebra.Etale.comp R A T
  obtain ⟨d⟩ := tower_basis b c
  exact power_chart ((ordering hx).compose (quadratic hu) reciprocal_unique) d
    (fun i => pair_lift_unit (hu.1 i)) hn hN

end RPH.Ordered.Family
