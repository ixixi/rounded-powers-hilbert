module

public import RPH.Exchange
public import Mathlib.Algebra.MonoidAlgebra.Degree
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.Order.Group.PiLex
public import Mathlib.Algebra.Order.Monoid.Prod

@[expose] public section


/-! Finite supports in a Laurent polynomial ring. Both ties and negative weights
are allowed. A tie is broken only inside a finite support. -/
noncomputable section
open AddMonoidAlgebra
open scoped Pointwise
namespace RPH.Laurent
abbrev Exponent (s l : ℕ) := Lex (Fin s → ℤ) ×ₗ Lex (Fin l → ℕ)
abbrev RingOf (K : Type) [Field K] (s l : ℕ) := AddMonoidAlgebra K (Exponent s l)
variable {K A W : Type} [Field K] [AddCommMonoid A] [LinearOrder A]
  [IsOrderedCancelAddMonoid A] [AddCommMonoid W] [LinearOrder W] [IsOrderedCancelAddMonoid W]

/-- A weight refined by the order on the exponents. -/
def key (w : A →+ W) : A →+ W ×ₗ A where
  toFun x := toLex (w x, x)
  map_zero' := by simp
  map_add' x y := by simp; rfl

def Leads (w : A →+ W) (f : AddMonoidAlgebra K A) (x : A) : Prop :=
  x ∈ f.coeff.support ∧ ∀ y ∈ f.coeff.support, key w y ≤ key w x

omit [IsOrderedCancelAddMonoid A] [IsOrderedCancelAddMonoid W] in
theorem exists_lead (w : A →+ W) {f : AddMonoidAlgebra K A} (h : f ≠ 0) :
    ∃ x, Leads w f x := by
  exact Finset.exists_max_image _ _ (Finsupp.support_nonempty_iff.mpr
    (fun e => h (AddMonoidAlgebra.ext e)))

omit [IsOrderedCancelAddMonoid A] [IsOrderedCancelAddMonoid W] in
theorem Leads.weight {w : A →+ W} {f : AddMonoidAlgebra K A} {x : A}
    (h : Leads w f x) (y : A) (hy : y ∈ f.coeff.support) : w y ≤ w x := by
  exact Prod.Lex.monotone_fst _ _ (h.2 y hy)

theorem Leads.unique_pair {w : A →+ W} {f g : AddMonoidAlgebra K A} {x y : A}
    (hx : Leads w f x) (hy : Leads w g y) {u v : A}
    (hu : u ∈ f.coeff.support) (hv : v ∈ g.coeff.support) (he : u+v=x+y) :
    u = x ∧ v = y := by
  have he' : key w u + key w v = key w x + key w y := by rw [← map_add, he, map_add]
  have he₁ : key w u = key w x :=
    (hx.2 u hu).eq_of_not_lt (fun h => (add_lt_add_of_lt_of_le h (hy.2 v hv)).ne he')
  have hu' : u = x := congrArg (fun z : W ×ₗ A => (ofLex z).2) he₁
  exact ⟨hu', add_left_cancel (hu' ▸ he : x + v = x + y)⟩

theorem Leads.mul_coeff {w : A →+ W} {f g : AddMonoidAlgebra K A} {x y : A}
    (hx : Leads w f x) (hy : Leads w g y) :
    (f*g).coeff (x+y) = f.coeff x * g.coeff y := by
  rw [coeff_mul, Finsupp.sum, Finset.sum_eq_single_of_mem x hx.1]
  · rw [Finsupp.sum, Finset.sum_eq_single_of_mem y hy.1, ite_eq_left rfl]
    intro v hv hne
    exact ite_eq_right (fun he => hne (hx.unique_pair hy hx.1 hv he).2)
  · intro u hu hne
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun v hv => ?_
    exact ite_eq_right (fun he => hne (hx.unique_pair hy hu hv he).1)

theorem Leads.mul {w : A →+ W} {f g : AddMonoidAlgebra K A} {x y : A}
    (hx : Leads w f x) (hy : Leads w g y) : Leads w (f*g) (x+y) := by
  constructor
  · rw [Finsupp.mem_support_iff, hx.mul_coeff hy]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hx.1) (Finsupp.mem_support_iff.mp hy.1)
  · intro u hu
    obtain ⟨v,hv,z,hz,rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset f g hu)
    rw [map_add, map_add]
    exact add_le_add (hx.2 _ hv) (hy.2 _ hz)

theorem product_support_iff (w : A →+ W) (f g : AddMonoidAlgebra K A) (B : W) :
    (∀ z ∈ (f*g).coeff.support, w z ≤ B) ↔
      ∀ x ∈ f.coeff.support, ∀ y ∈ g.coeff.support, w x + w y ≤ B := by
  constructor
  · intro h x hx y hy
    obtain ⟨a,ha⟩ := exists_lead w (f := f) (by
      rintro rfl; simp at hx)
    obtain ⟨b,hb⟩ := exists_lead w (f := g) (by
      rintro rfl; simp at hy)
    exact le_trans (add_le_add (ha.weight x hx) (hb.weight y hy))
      (by rw [← map_add]; exact h _ (ha.mul hb).1)
  · intro h z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset f g hz)
    rw [map_add]
    exact h _ hx _ hy

/-- The degree in an arbitrary integral linear form is additive. -/
theorem weighted_degree {s l : ℕ} (w : Exponent s l →+ ℤ)
    {f g : RingOf K s l} (hf : f ≠ 0) (hg : g ≠ 0) :
    ∃ x y, Leads w f x ∧ Leads w g y ∧ Leads w (f*g) (x+y) ∧
      w (x+y) = w x + w y := by
  obtain ⟨x,hx⟩ := exists_lead w hf
  obtain ⟨y,hy⟩ := exists_lead w hg
  exact ⟨x,y,hx,hy,hx.mul hy,map_add _ _ _⟩

end RPH.Laurent
