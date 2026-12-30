module

public import RPH.LabelTransportRoots
public import Mathlib.Tactic.LinearCombination

@[expose] public section


/-! The two lifts of the ordinary value of x + 1/x, followed by Nth roots. -/
noncomputable section
open Equiv RPH.Product
open scoped Classical
namespace RPH.LabelTransport

variable {I K : Type*} [Field K] {N : ℕ} [NeZero N] {ζ : K}

/-- The zero point is excluded even for w = 0. -/
abbrev PairSheets (N : ℕ) (w : I → K) :=
  {z : I × K // z.2 ≠ 0 ∧ z.2 ^ N + (z.2 ^ N)⁻¹ = w z.1}

def branch (b : Bool) (t : K) := if b then t⁻¹ else t

theorem branch_ne (b : Bool) {t : K} (ht : t ≠ 0) : branch b t ≠ 0 := by
  cases b <;> simp [branch,ht]

theorem branch_inv (b : Bool) (t : K) : branch (!b) t = (branch b t)⁻¹ := by
  cases b <;> simp [branch]

theorem branch_pow (b : Bool) (t : K) (n : ℕ) : (branch b t)^n = branch b (t^n) := by
  cases b <;> simp [branch,inv_pow]

theorem branch_sum (b : Bool) (t : K) : branch b t + (branch b t)⁻¹ = t + t⁻¹ := by
  cases b <;> simp [branch,add_comm]

theorem branch_injective {t : K} (ht : t ≠ 0)
    (h₁ : t + t⁻¹ ≠ 2) (h₂ : t + t⁻¹ ≠ -2) :
    Function.Injective (fun b => branch b t) := by
  have h : t ≠ t⁻¹ := by
    intro he
    have ha : (t - 1) * (t + 1) = 0 := by
      have hm := mul_inv_cancel₀ ht
      rw [← he] at hm
      linear_combination hm
    rcases mul_eq_zero.mp ha with ha | ha
    · exact h₁ (by rw [sub_eq_zero.mp ha,inv_one]; ring)
    · exact h₂ (by rw [eq_neg_of_add_eq_zero_left ha]; simp; ring)
  rintro (_|_) (_|_) <;> simp [branch,h,Ne.symm h]

theorem branch_cases {t u : K} (ht : t ≠ 0) (hu : u ≠ 0)
    (h : u + u⁻¹ = t + t⁻¹) : ∃ b, u = branch b t := by
  have ha : (u-t) * (u-t⁻¹) = 0 := by
    linear_combination u * h + mul_inv_cancel₀ ht - mul_inv_cancel₀ hu
  rcases mul_eq_zero.mp ha with ha | ha
  · exact ⟨false,sub_eq_zero.mp ha⟩
  · exact ⟨true,sub_eq_zero.mp ha⟩

theorem pair_origin [CharZero K] [IsAlgClosed K] (N : ℕ) [NeZero N] (w : K) :
    ∃ r : K, r ≠ 0 ∧ r^N + (r^N)⁻¹ = w := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (w^2 - 4) (show 0 < 2 by decide)
  let t := (w+s)/2
  have ht : t * (w-t) = 1 := by
    dsimp [t]
    linear_combination -hs / 4
  have h0 : t ≠ 0 := left_ne_zero_of_mul_eq_one ht
  have h1 : t⁻¹ = w-t := by
    apply mul_left_cancel₀ h0
    rw [mul_inv_cancel₀ h0,ht]
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq t (NeZero.pos N)
  refine ⟨r,?_,by rw [hr,h1]; ring⟩
  intro h
  exact h0 (by rw [← hr,h,zero_pow (NeZero.ne N)])

variable {w r : I → K}

omit [NeZero N] in
theorem branch_deck (hζ : IsPrimitiveRoot ζ N) (t : K) (b : Bool) (a : ZMod N) :
    (branch b t * ζ ^ a.val)^N = branch b (t^N) := by
  rw [mul_pow,branch_pow,← pow_mul,Nat.mul_comm _ N,pow_mul,hζ.pow_eq_one,one_pow,mul_one]

def pairLift (hζ : IsPrimitiveRoot ζ N) (hr : ∀ i, r i ≠ 0)
    (he : ∀ i, (r i)^N + ((r i)^N)⁻¹ = w i) (z : I × Bool × ZMod N) :
    PairSheets N w :=
  ⟨(z.1,branch z.2.1 (r z.1) * ζ ^ z.2.2.val),
    mul_ne_zero (branch_ne _ (hr _)) (pow_ne_zero _ (hζ.isUnit (NeZero.ne N)).ne_zero),by
      dsimp only
      rw [branch_deck hζ,branch_sum,he]⟩

def pairChart (hζ : IsPrimitiveRoot ζ N) (hr : ∀ i, r i ≠ 0)
    (he : ∀ i, (r i)^N + ((r i)^N)⁻¹ = w i)
    (h₁ : ∀ i, w i ≠ 2) (h₂ : ∀ i, w i ≠ -2) :
    I × Bool × ZMod N ≃ PairSheets N w :=
  Equiv.ofBijective (pairLift hζ hr he) (by
    constructor
    · rintro ⟨i,b,a⟩ ⟨j,c,d⟩ h
      have hi : i = j := congrArg (fun z => z.val.1) h
      subst j
      have ht : branch b (r i) * ζ ^ a.val = branch c (r i) * ζ ^ d.val :=
        congrArg (fun z => z.val.2) h
      have hb : b = c := by
        apply branch_injective (pow_ne_zero N (hr i)) (by rw [he]; exact h₁ i)
          (by rw [he]; exact h₂ i)
        have hv := congrArg (fun t : K => t^N) ht
        rw [branch_deck hζ,branch_deck hζ] at hv
        exact hv
      subst c
      have ha : a = d :=
        residue_injective hζ (mul_left_cancel₀ (branch_ne _ (hr i)) ht)
      subst d
      rfl
    · rintro ⟨⟨i,t⟩,ht,ht'⟩
      obtain ⟨b,hb⟩ := branch_cases (pow_ne_zero N (hr i)) (pow_ne_zero N ht)
        (ht'.trans (he i).symm)
      obtain ⟨a,_,ha⟩ := residue hζ (branch b (r i)) t (branch_ne _ (hr i))
        (by rw [branch_pow]; exact hb)
      exact ⟨(i,b,a),Subtype.ext (Prod.ext rfl ha)⟩)

theorem pair_block (hζ : IsPrimitiveRoot ζ N) (hr : ∀ i, r i ≠ 0)
    (he : ∀ i, (r i)^N + ((r i)^N)⁻¹ = w i)
    (h₁ : ∀ i, w i ≠ 2) (h₂ : ∀ i, w i ≠ -2) (s : PairSheets N w) :
    ((pairChart hζ hr he h₁ h₂).symm s).1 = s.val.1 := by
  obtain ⟨z,rfl⟩ := (pairChart hζ hr he h₁ h₂).surjective s
  rw [symm_apply_apply]
  rfl

end RPH.LabelTransport
