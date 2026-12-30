module

public import RPH.GroupApply
public import RPH.GroupConstants
public import RPH.GroupSeparate

@[expose] public section


/-! Specialization of the geometric generic group under preservation
of the action on the roots of the entire product. -/
noncomputable section
open Polynomial
open scoped Classical
namespace RPH.Joint
variable {I : Type} [Fintype I] {k : ℕ}

theorem geometric_specialization (h : Geometric) (d : I → ℕ) (hd : ∀ i, 2 ≤ d i ∧ d i ≤ k)
    (c b : Coeff) (u : I → ℤ) (hc : ∀ i a, c (d i) a ≠ 0) (hu : Distinct d u)
    (z : Fin k → ℤ) (hp : Preserved (∏ i, factors d hd c b u i) z) :
    Direct d (fun i => specialize (factors d hd c b u i) z) := by
  obtain ⟨-,hs,hg⟩ := hp
  rw [specialize,Polynomial.map_prod] at hs
  rw [specialize,Polynomial.map_prod,generic,Polynomial.map_prod] at hg
  have he (i) : (specialize (factors d hd c b u i) z).natDegree = d i := by
    have h1 : 0 < d i := by have := (hd i).1; omega
    obtain ⟨hm,he⟩ := factor_shape (hd i).2 h1 (c (d i)) (offset (b (d i)) (u i))
    exact (hm.natDegree_map _).trans he
  exact direct_of_order d _ he hs ((same_order hg).symm.trans
    (geometric_direct h d hd c b u hc hu).order)

end RPH.Joint
