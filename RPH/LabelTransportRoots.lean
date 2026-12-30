module

public import RPH.LabelTransportActual
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section


/-! Choosing origins for the power cover. The prescribed product determines
one arbitrary residue class for the sum, including when N = 1. -/
noncomputable section
open Equiv RPH.Product
open scoped Classical
namespace RPH.LabelTransport

variable {I K : Type*} [Field K] {N : ℕ} [NeZero N] {ζ : K}

theorem residue (hζ : IsPrimitiveRoot ζ N) (R ρ : K) (hR : R ≠ 0) (he : ρ^N = R^N) :
    ∃ b : ZMod N, ζ ^ b.val = ρ / R ∧ R * ζ ^ b.val = ρ := by
  have h : (ρ/R)^N = 1 := by rw [div_pow,he,div_self (pow_ne_zero _ hR)]
  obtain ⟨i,hi,hp⟩ := hζ.eq_pow_of_pow_eq_one h
  refine ⟨i,?_,?_⟩
  · rw [ZMod.val_natCast,Nat.mod_eq_of_lt hi,hp]
  · rw [ZMod.val_natCast,Nat.mod_eq_of_lt hi,hp,mul_div_cancel₀ _ hR]

theorem residue_injective (hζ : IsPrimitiveRoot ζ N) :
    Function.Injective (fun a : ZMod N => ζ ^ a.val) :=
  fun a b h => ZMod.val_injective N (hζ.pow_inj a.val_lt b.val_lt h)

theorem residue_succ (hζ : IsPrimitiveRoot ζ N) (a : ZMod N) :
    ζ ^ (a+1).val = ζ * ζ ^ a.val := by
  rw [← pow_succ']
  apply pow_eq_pow_of_modEq _ hζ.pow_eq_one
  rw [← ZMod.natCast_eq_natCast_iff]
  simp

theorem choice_product [Fintype I] (hζ : IsPrimitiveRoot ζ N) (r : I → K)
    (π : Perm I) (a : I → ZMod N) :
    (∏ i, r (π i) * ζ ^ (a i).val) = (∏ i, r i) * ζ ^ (∑ i, a i).val := by
  rw [Finset.prod_mul_distrib,Equiv.prod_comp π r,Finset.prod_pow_eq_pow_sum]
  congr 1
  apply pow_eq_pow_of_modEq _ hζ.pow_eq_one
  rw [← ZMod.natCast_eq_natCast_iff]
  simp

theorem prescribed [Fintype I] (hζ : IsPrimitiveRoot ζ N) (r : I → K)
    (hr : ∀ i, r i ≠ 0) (ρ : K) (hρ : ρ^N = ∏ i, (r i)^N) :
    ∃ b : ZMod N, ζ ^ b.val = ρ / (∏ i, r i) ∧
      ∀ (π : Perm I) (a : I → ZMod N),
        (∏ i, r (π i) * ζ ^ (a i).val) = ρ ↔ ∑ i, a i = b := by
  have h0 : ∏ i, r i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hr i
  obtain ⟨b,hb,h⟩ := residue hζ _ ρ h0 (by rw [Finset.prod_pow] at hρ; exact hρ)
  refine ⟨b,hb,fun π a => ?_⟩
  rw [choice_product hζ,← h,mul_right_inj' h0]
  exact (residue_injective hζ).eq_iff

/-- A sheet carries its block index and an Nth root of the value at that block. -/
abbrev RootSheets (N : ℕ) (x : I → K) := {z : I × K // z.2 ^ N = x z.1}

theorem origin_ne {x r : I → K} (hx : ∀ i, x i ≠ 0) (hr : ∀ i, (r i)^N = x i)
    (i : I) : r i ≠ 0 := by
  intro h
  exact hx i (by rw [← hr,h,zero_pow (NeZero.ne _)])

def liftRoot (hζ : IsPrimitiveRoot ζ N) {x : I → K} (r : I → K)
    (hr : ∀ i, (r i)^N = x i) (z : I × ZMod N) : RootSheets N x :=
  ⟨(z.1,r z.1 * ζ ^ z.2.val),by
    change (r z.1 * ζ ^ z.2.val) ^ N = _
    rw [mul_pow,hr,← pow_mul,Nat.mul_comm _ N,pow_mul,hζ.pow_eq_one,one_pow,mul_one]⟩

def rootChart (hζ : IsPrimitiveRoot ζ N) {x : I → K} (hx : ∀ i, x i ≠ 0)
    (r : I → K) (hr : ∀ i, (r i)^N = x i) : I × ZMod N ≃ RootSheets N x :=
  Equiv.ofBijective (liftRoot hζ r hr) (by
    constructor
    · rintro ⟨i,a⟩ ⟨j,b⟩ h
      have hi : i = j := congrArg (fun z => z.val.1) h
      subst j
      have he : r i * ζ ^ a.val = r i * ζ ^ b.val := congrArg (fun z => z.val.2) h
      exact Prod.ext rfl (residue_injective hζ (mul_left_cancel₀ (origin_ne hx hr i) he))
    · rintro ⟨⟨i,t⟩,ht⟩
      obtain ⟨b,_,hb⟩ := residue hζ (r i) t (origin_ne hx hr i) (by rw [hr]; exact ht)
      exact ⟨(i,b),Subtype.ext (Prod.ext rfl hb)⟩)

def rotate (hζ : IsPrimitiveRoot ζ N) (x : I → K) : Perm (RootSheets N x) where
  toFun z := ⟨(z.val.1,ζ*z.val.2),by simp [mul_pow,hζ.pow_eq_one,z.property]⟩
  invFun z := ⟨(z.val.1,ζ⁻¹*z.val.2),by simp [mul_pow,inv_pow,hζ.pow_eq_one,z.property]⟩
  left_inv z := Subtype.ext (Prod.ext rfl (inv_mul_cancel_left₀
    (hζ.isUnit (NeZero.ne N)).ne_zero _))
  right_inv z := Subtype.ext (Prod.ext rfl (mul_inv_cancel_left₀
    (hζ.isUnit (NeZero.ne N)).ne_zero _))

theorem chart_rotate (hζ : IsPrimitiveRoot ζ N) {x : I → K} (hx : ∀ i, x i ≠ 0)
    (r : I → K) (hr : ∀ i, (r i)^N = x i) :
    (rootChart hζ hx r hr).symm.permCongr (rotate hζ x) = shift (fun _ => 1) := by
  let f := rootChart hζ hx r hr
  apply Perm.ext
  rintro ⟨i,a⟩
  change (f.symm.permCongr _) (i,a) = _
  rw [permCongr_apply,Equiv.symm_symm,shift_apply]
  apply f.symm_apply_eq.mpr
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change ζ * (r i * ζ ^ a.val) = r i * ζ ^ (a+1).val
  rw [residue_succ hζ,mul_left_comm]

end RPH.LabelTransport
