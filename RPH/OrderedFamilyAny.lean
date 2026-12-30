module

public import RPH.OrderedFamilyProduct

@[expose] public section


/-! The same point descriptions and finite étaleness for all commutative
base rings. In degree zero a prescribed product need not give a nonempty
cover, since the empty product is one. -/
noncomputable section
open Polynomial
namespace RPH.Ordered.Family
variable {s N : ℕ} {R : Type} [CommRing R] {p : R[X]} {ρ : Rˣ}

def FiniteEtale (F : Rule R s) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (x : Fin s → A),
    Models F x ∧ Module.Finite R A ∧ Algebra.Etale R A

theorem trivial_base [Subsingleton R] (F : Rule R s)
    (h : ∀ (A : Type) [CommRing A] [Subsingleton A] (φ : R →+* A) (z : Fin s → A),
      F φ z) : FiniteEtale F := by
  refine ⟨R,inferInstance,inferInstance,0,⟨?_,?_⟩,inferInstance,inferInstance⟩
  · intro B _ _ f
    have := Algebra.subsingleton R B
    exact h B _ _
  intro B _ _ z _
  have := Algebra.subsingleton R B
  exact ⟨Algebra.ofId R B,fun _ => Subsingleton.elim _ _,
    fun f _ => AlgHom.ext (fun _ => Subsingleton.elim _ _)⟩

theorem free_etale (hm : p.Monic) (hd : p.natDegree = s) (hs : p.Separable)
    (hc : IsUnit (p.eval 0)) (hn : 0 < N) (hN : IsUnit (N : R)) :
    FiniteEtale (Free p s N) := by
  cases subsingleton_or_nontrivial R
  · exact trivial_base _ (fun _ _ _ _ _ => Subsingleton.elim _ _)
  obtain ⟨A,_,_,_,x,hx,⟨b⟩,he⟩ := free hm hd hs hc hn hN
  exact ⟨A,inferInstance,inferInstance,x,hx,Module.Finite.of_basis b,he⟩

theorem pair_etale (hm : p.Monic) (hd : p.natDegree = s) (hs : p.Separable)
    (hp : IsUnit (p.eval 2)) (hm' : IsUnit (p.eval (-2))) (hn : 0 < N)
    (hN : IsUnit (N : R)) : FiniteEtale (Pair p s N) := by
  cases subsingleton_or_nontrivial R
  · exact trivial_base _ (fun _ _ _ _ _ => ⟨0,Subsingleton.elim _ _,
      fun _ => Subsingleton.elim _ _⟩)
  obtain ⟨A,_,_,_,x,hx,⟨b⟩,he⟩ := pair hm hd hs hp hm' hn hN
  exact ⟨A,inferInstance,inferInstance,x,hx,Module.Finite.of_basis b,he⟩

theorem product_etale (hm : p.Monic) (hd : p.natDegree = s) (hs : p.Separable)
    (hc : p.eval 0 = (-1 : R)^s * ρ.val ^ N) (hn : 0 < N) (hN : IsUnit (N : R)) :
    FiniteEtale (Product p s N ρ) := by
  have hu : IsUnit (p.eval 0) := by
    rw [hc]
    exact (isUnit_one.neg.pow s).mul (ρ.isUnit.pow N)
  obtain ⟨A,_,_,x,hx,_,_⟩ := free_etale hm hd hs hu hn hN
  let r := Units.map (algebraMap R A).toMonoidHom ρ
  have hh : ∏ i, x i ^ N = r.val ^ N := roots_product hc hx.base
  obtain ⟨I,ht,hf,hI⟩ := product_component x r hh (by simpa using hN.map (algebraMap R A))
  exact ⟨A ⧸ I,inferInstance,inferInstance,_,product_quotient hx I hI,
    Module.Finite.trans A _,Algebra.Etale.comp R A _⟩

end RPH.Ordered.Family
