module

public import RPH.LabelTransportPair
public import Mathlib.Algebra.Group.Subgroup.Pointwise

@[expose] public section


/-! Regular deck action on each ordinary reciprocal fiber. -/
noncomputable section
open Equiv RPH.Product
open scoped Classical
namespace RPH.LabelTransport

variable {I K : Type*} [Field K] {N : ℕ} [NeZero N] {ζ : K}

def spin (hζ : IsPrimitiveRoot ζ N) (w : I → K) : Perm (PairSheets N w) where
  toFun s := ⟨(s.val.1,ζ * s.val.2),mul_ne_zero (hζ.isUnit (NeZero.ne N)).ne_zero s.property.1,
    by simp [mul_pow,hζ.pow_eq_one,s.property.2]⟩
  invFun s := ⟨(s.val.1,ζ⁻¹ * s.val.2),
    mul_ne_zero (inv_ne_zero (hζ.isUnit (NeZero.ne N)).ne_zero) s.property.1,
    by simp [mul_pow,inv_pow,hζ.pow_eq_one,s.property.2]⟩
  left_inv s := Subtype.ext (Prod.ext rfl (inv_mul_cancel_left₀
    (hζ.isUnit (NeZero.ne N)).ne_zero _))
  right_inv s := Subtype.ext (Prod.ext rfl (mul_inv_cancel_left₀
    (hζ.isUnit (NeZero.ne N)).ne_zero _))

def reflect (N : ℕ) (w : I → K) : Perm (PairSheets N w) where
  toFun s := ⟨(s.val.1,s.val.2⁻¹),inv_ne_zero s.property.1,by
    dsimp only
    rw [inv_pow,inv_inv,add_comm,s.property.2]⟩
  invFun s := ⟨(s.val.1,s.val.2⁻¹),inv_ne_zero s.property.1,by
    dsimp only
    rw [inv_pow,inv_inv,add_comm,s.property.2]⟩
  left_inv s := Subtype.ext (Prod.ext rfl (inv_inv _))
  right_inv s := Subtype.ext (Prod.ext rfl (inv_inv _))

def pairGroup (hζ : IsPrimitiveRoot ζ N) (w : I → K) : Subgroup (Perm (PairSheets N w)) :=
  Subgroup.closure {spin hζ w, reflect N w}

variable {w : I → K}

theorem normal_form (hζ : IsPrimitiveRoot ζ N) {g : Perm (PairSheets N w)}
    (hg : g ∈ pairGroup hζ w) :
    ∃ (b : Bool) (c : K), c^N = 1 ∧ ∀ s, (g s).val = (s.val.1,branch b s.val.2 * c) := by
  unfold pairGroup at hg
  induction hg using Subgroup.closure_induction_left with
  | one =>
    refine ⟨false,1,one_pow _,fun s => ?_⟩
    simp [branch]
  | mul_left x hx y _ ih =>
    obtain ⟨b,c,hc,h⟩ := ih
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · refine ⟨b,ζ*c,by rw [mul_pow,hζ.pow_eq_one,hc,one_mul],fun s => ?_⟩
      change ((y s).val.1,ζ * (y s).val.2) = _
      rw [h]
      exact Prod.ext rfl (mul_left_comm _ _ _)
    · obtain rfl := Set.mem_singleton_iff.mp hx
      refine ⟨!b,c⁻¹,by rw [inv_pow,hc,inv_one],fun s => ?_⟩
      change ((y s).val.1,(y s).val.2⁻¹) = _
      rw [h]
      simp [branch_inv,mul_comm]
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨b,c,hc,h⟩ := ih
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · refine ⟨b,ζ⁻¹*c,by rw [mul_pow,inv_pow,hζ.pow_eq_one,hc,inv_one,one_mul],fun s => ?_⟩
      change ((y s).val.1,ζ⁻¹ * (y s).val.2) = _
      rw [h]
      exact Prod.ext rfl (mul_left_comm _ _ _)
    · obtain rfl := Set.mem_singleton_iff.mp hx
      refine ⟨!b,c⁻¹,by rw [inv_pow,hc,inv_one],fun s => ?_⟩
      change ((y s).val.1,(y s).val.2⁻¹) = _
      rw [h]
      simp [branch_inv,mul_comm]

def pairAction (hζ : IsPrimitiveRoot ζ N) (w : I → K) (l : Bool × ZMod N) :
    pairGroup hζ w :=
  ⟨spin hζ w ^ l.2.val * (if l.1 then reflect N w else 1),
    Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)
      (by split
          · exact Subgroup.subset_closure (by simp)
          · exact Subgroup.one_mem _)⟩

theorem spin_pow (hζ : IsPrimitiveRoot ζ N) (m : ℕ) (s : PairSheets N w) :
    ((spin hζ w ^ m) s).val = (s.val.1, s.val.2 * ζ ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    change (((spin hζ w ^ m) s).val.1,ζ * ((spin hζ w ^ m) s).val.2) = _
    rw [ih,pow_succ']
    exact Prod.ext rfl (mul_left_comm _ _ _)

theorem pairAction_apply (hζ : IsPrimitiveRoot ζ N) (l : Bool × ZMod N)
    (s : PairSheets N w) :
    ((pairAction hζ w l).val s).val =
      (s.val.1,branch l.1 s.val.2 * ζ ^ l.2.val) := by
  change ((spin hζ w ^ l.2.val) ((if l.1 then reflect N w else 1) s)).val = _
  rw [spin_pow]
  cases l with
  | mk b a => cases b <;> rfl

theorem pairAction_surjective (hζ : IsPrimitiveRoot ζ N) (w : I → K) :
    Function.Surjective (pairAction hζ w) := by
  rintro ⟨g,hg⟩
  obtain ⟨b,c,hc,h⟩ := normal_form hζ hg
  obtain ⟨a,ha,hc'⟩ := hζ.eq_pow_of_pow_eq_one hc
  refine ⟨(b,a),Subtype.ext (Perm.ext fun s => Subtype.ext ?_)⟩
  change ((pairAction hζ w (b,a)).val s).val = (g s).val
  rw [pairAction_apply,h]
  simp only [ZMod.val_natCast,Nat.mod_eq_of_lt ha,hc']


theorem pair_free (hζ : IsPrimitiveRoot ζ N) (h₁ : ∀ i, w i ≠ 2)
    (h₂ : ∀ i, w i ≠ -2) (s : PairSheets N w) :
    Function.Injective (fun l => (pairAction hζ w l).val s) := by
  rintro ⟨b,a⟩ ⟨c,d⟩ h
  have hp := congrArg (fun z : PairSheets N w => z.val.2) h
  simp only [pairAction_apply] at hp
  have hb : b = c := by
    apply branch_injective (pow_ne_zero N s.property.1) (by rw [s.property.2]; exact h₁ _)
      (by rw [s.property.2]; exact h₂ _)
    have hv := congrArg (fun t : K => t^N) hp
    rw [branch_deck hζ,branch_deck hζ] at hv
    exact hv
  subst c
  have ha : a = d := residue_injective hζ (mul_left_cancel₀ (branch_ne _ s.property.1) hp)
  subst d
  rfl

theorem pair_regular (hζ : IsPrimitiveRoot ζ N) (h₁ : ∀ i, w i ≠ 2)
    (h₂ : ∀ i, w i ≠ -2) (s t : PairSheets N w) (he : s.val.1 = t.val.1) :
    ∃! g : pairGroup hζ w, g.val s = t := by
  obtain ⟨b,hb⟩ := branch_cases (pow_ne_zero N s.property.1) (pow_ne_zero N t.property.1)
    (by rw [s.property.2,t.property.2,he])
  obtain ⟨a,_,ha⟩ := residue hζ (branch b s.val.2) t.val.2 (branch_ne _ s.property.1)
    (by rw [branch_pow]; exact hb)
  have he' : (pairAction hζ w (b,a)).val s = t := by
    apply Subtype.ext
    rw [pairAction_apply]
    exact Prod.ext he ha
  refine ⟨_,he',fun g hg => ?_⟩
  obtain ⟨l,rfl⟩ := pairAction_surjective hζ w g
  exact congrArg _ (pair_free hζ h₁ h₂ s (hg.trans he'.symm))

theorem pair_card (hζ : IsPrimitiveRoot ζ N) (h₁ : ∀ i, w i ≠ 2) (h₂ : ∀ i, w i ≠ -2)
    (s : PairSheets N w) : Nat.card (pairGroup hζ w) = 2*N := by
  have hi : Function.Injective (pairAction hζ w) :=
    fun _ _ he => pair_free hζ h₁ h₂ s (congrArg (fun g => g.val s) he)
  let f := Equiv.ofBijective (pairAction hζ w) ⟨hi,pairAction_surjective hζ w⟩
  rw [← Nat.card_congr f,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_bool,
    ZMod.card]

end RPH.LabelTransport
