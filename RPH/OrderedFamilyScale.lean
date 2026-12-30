module

public import RPH.OrderedFamilyAction

@[expose] public section


/-! Multiplication by roots of unity on the coordinates. The fixed-product
case uses precisely the twists of product one. -/
noncomputable section
open Polynomial
namespace RPH.Ordered.Family
variable {s N : ℕ} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] {F : Rule R s} {x : Fin s → A} {p : R[X]} {ρ : Rˣ} {φ : R →+* B}
  {z c : Fin s → B}

theorem free_scale (h : Free p s N φ z) (hc : ∀ i, c i ^ N = 1) :
    Free p s N φ (c * z) := by
  unfold Free
  simp only [Pi.mul_apply,mul_pow,hc,one_mul]
  exact h

theorem product_scale (h : Product p s N ρ φ z) (hc : ∀ i, c i ^ N = 1)
    (h1 : ∏ i, c i = 1) : Product p s N ρ φ (c * z) := by
  refine ⟨free_scale h.1 hc,?_⟩
  simp only [Pi.mul_apply,Finset.prod_mul_distrib,h1,one_mul,h.2]

theorem pair_scale (h : Pair p s N φ z) (hc : ∀ i, c i ^ N = 1) :
    Pair p s N φ (c * z) := by
  unfold Pair
  simp only [Pi.mul_apply,mul_pow,hc,one_mul]
  exact h

def Admits (F : Rule R s) (a : Fin s → Rˣ) : Prop :=
  ∀ {B : Type} [CommRing B] {φ : R →+* B} {z}, F φ z → F φ (fun i => φ (a i).val * z i)

def Admits.scale {a : Fin s → Rˣ} (h : Admits F a) : Motion F where
  move φ z i := φ (a i).val * z i
  valid := h
  natural := by
    intro B C _ _ φ ψ z _
    funext i
    exact map_mul ψ _ _

theorem Admits.aut {a : Fin s → Rˣ} (h : Admits F a) (h' : Admits F a⁻¹)
    (hx : Models F x) : ∃ e : A ≃ₐ[R] A, ∀ i, e (x i) = algebraMap R A (a i).val * x i := by
  have hv : h.scale.Inverts h'.scale := by
    intro B _ φ z _
    funext i
    simp only [scale,Pi.inv_apply,← mul_assoc,← map_mul,Units.mul_inv,map_one,one_mul]
  have hu : h'.scale.Inverts h.scale := by
    intro B _ φ z _
    funext i
    simp only [scale,Pi.inv_apply,← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul]
  obtain ⟨e,he⟩ := hx.substitution hv hu
  exact ⟨e,congrFun (he A (algebraMap R A) ⟨RingHom.id A,rfl⟩)⟩

theorem twist_image {a : Fin s → Rˣ} (ha : ∀ i, a i ^ N = 1)
    (φ : R →+* B) (i) : φ (a i).val ^ N = 1 := by
  rw [← map_pow,← Units.val_pow_eq_pow_val,ha,Units.val_one,map_one]

theorem twist_inv {a : Fin s → Rˣ} (ha : ∀ i, a i ^ N = 1)
    (i) : a⁻¹ i ^ N = 1 := by
  rw [Pi.inv_apply,inv_pow,ha,inv_one]

theorem free_admits {a : Fin s → Rˣ} (ha : ∀ i, a i ^ N = 1) :
    Admits (Free p s N) a := by
  intro B _ φ z h
  exact free_scale (c := fun i => φ (a i).val) h (twist_image ha φ)

theorem product_admits {a : Fin s → Rˣ} (ha : ∀ i, a i ^ N = 1) (h1 : ∏ i, a i = 1) :
    Admits (Product p s N ρ) a := by
  intro B _ φ z h
  refine product_scale (c := fun i => φ (a i).val) h (twist_image ha φ) ?_
  change (∏ i, φ ((Units.coeHom R) (a i))) = 1
  rw [← map_prod,← map_prod,h1,map_one,map_one]

theorem pair_admits {a : Fin s → Rˣ} (ha : ∀ i, a i ^ N = 1) :
    Admits (Pair p s N) a := by
  intro B _ φ z h
  exact pair_scale (c := fun i => φ (a i).val) h (twist_image ha φ)

end RPH.Ordered.Family
