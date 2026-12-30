module

public import RPH.CriticalOpen
public import RPH.CriticalSpecial

@[expose] public section


/-! The free and fixed-product families on explicit nonempty open subsets. -/
noncomputable section
open Polynomial
namespace RPH.Critical

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
variable {d : ℕ}

def freePoly (K : Type) [Field K] (d : ℕ) : Params (d-1) K :=
  freeGuard d (form d MvPolynomial.X)

def prodPoly (d : ℕ) (c : K) : Params (d-2) K :=
  prodGuard d (prodForm d (MvPolynomial.C c) MvPolynomial.X)

theorem freePoly_test (hd : 2 ≤ d) (v : Fin (d-1) → K) :
    MvPolynomial.eval v (freePoly K d) ≠ 0 ↔ Free (form d v) := by
  rw [freePoly,freeGuard_map,form_map]
  simp only [MvPolynomial.eval_X,freeGuard_test hd (form_degree hd _)]

theorem prodPoly_test (hd : 2 ≤ d) (c : K) (v : Fin (d-2) → K) :
    MvPolynomial.eval v (prodPoly d c) ≠ 0 ↔
      Simple (numer (prodForm d c v)) (-(prodForm d c v).derivative) := by
  rw [prodPoly,prodGuard_map,prodForm_map]
  simp only [MvPolynomial.eval_C,MvPolynomial.eval_X]
  have hh := prodForm_shape hd c v
  exact prodGuard_test hd hh.1 hh.2

theorem freePoly_ne (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (hd : 2 ≤ d) :
    freePoly K d ≠ 0 := by
  have ht := trin_good hd (one_ne_zero (α := K))
  have h : Free (form d (single d (1:K))) := by
    rw [Free,form_zero hd,single_form hd]
    exact ht
  intro he
  exact (freePoly_test hd _).mpr h (by rw [he,map_zero])

theorem prodPoly_ne (hd : 2 ≤ d) {c : K} (hc : c ≠ 0) : prodPoly d c ≠ 0 := by
  have h := prodPoly_test hd c 0
  rw [prod_special] at h
  intro he
  exact h.mpr (prod_good hd hc) (by rw [he,map_zero])

theorem free (hd : 2 ≤ d) (v : Fin (d-1) → K) (hv : MvPolynomial.eval v (freePoly K d) ≠ 0) :
    let F := form d v
    F.natDegree = d ∧ F.derivative.natDegree = d-1 ∧ Free F ∧
      {x | F.derivative.eval x = 0}.ncard = d-1 ∧
      (F.eval '' {x | F.derivative.eval x = 0}).ncard = d-1 := by
  have hf := (freePoly_test hd v).mp hv
  have he : (form d v).derivative.natDegree = d-1 := by rw [natDegree_derivative,form_degree hd]
  exact ⟨form_degree hd v,he,hf,simple_count hf.1 he⟩

def Product (d : ℕ) (G : K[X]) : Prop :=
  G.Monic ∧ G.natDegree = d ∧ (numer G).natDegree = d ∧ (numer G).eval 0 ≠ 0 ∧
  (numer G).Separable ∧
  (∀ x, (numer G).eval x = 0 → x ≠ 0 ∧ -G.eval x / x = -(G.derivative.eval x)) ∧
  Set.InjOn (fun x => -G.eval x / x) {x | (numer G).eval x = 0} ∧
  {x | (numer G).eval x = 0}.ncard = d ∧
  ((fun x => -G.eval x / x) '' {x | (numer G).eval x = 0}).ncard = d

theorem prod_result (hd : 2 ≤ d) {G : K[X]} (hm : G.Monic) (he : G.natDegree = d)
    (hc : G.eval 0 ≠ 0) (hs : Simple (numer G) (-G.derivative)) : Product d G := by
  have hn := numer_degree hd hm he
  have hi : Set.InjOn (fun x => -G.eval x / x) {x | (numer G).eval x = 0} := by
    intro x hx y hy h
    apply hs.2 hx hy
    dsimp only
    rw [(prod_value hc hx).2,(prod_value hc hy).2]
    exact h
  refine ⟨hm,he,hn,by rw [numer_zero]; exact neg_ne_zero.mpr hc,hs.1,?_,hi,?_⟩
  · intro x hx
    obtain ⟨hx',h⟩ := prod_value hc hx
    rw [eval_neg] at h
    exact ⟨hx',h.symm⟩
  · rw [hi.ncard_image]
    exact ⟨(simple_count hs hn).1,(simple_count hs hn).1⟩

theorem product (hd : 2 ≤ d) {c : K} (hc : c ≠ 0) (v : Fin (d-2) → K)
    (hv : MvPolynomial.eval v (prodPoly d c) ≠ 0) : Product d (prodForm d c v) := by
  obtain ⟨hm,he⟩ := prodForm_shape hd c v
  exact prod_result hd hm he (by rwa [prodForm_zero hd]) ((prodPoly_test hd _ _).mp hv)

end RPH.Critical
