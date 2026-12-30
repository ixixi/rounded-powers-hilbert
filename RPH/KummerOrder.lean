module

public import RPH.KummerNorm
public import RPH.LogGlobal

@[expose] public section


/-! Orders at prime divisors in a finite affine atlas. A prime may occur
in several charts. Repetitions do not change the divisibility test. -/
noncomputable section
open RPH.DivisorOrder Multiplicative
namespace RPH.Kummer
variable {L : Type} [Field L]

def integerOrder (v : AddValuation L (WithTop ℤ)) : Lˣ →* Multiplicative ℤ where
  toFun x := ofAdd ((v x).untop (v.ne_top_iff.mpr x.ne_zero))
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply WithTop.coe_injective
    rw [toAdd_ofAdd,WithTop.coe_untop,Units.val_one,v.map_one]
    rfl
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    apply WithTop.coe_injective
    rw [toAdd_ofAdd,toAdd_mul,toAdd_ofAdd,toAdd_ofAdd,WithTop.coe_add,
      WithTop.coe_untop,WithTop.coe_untop,WithTop.coe_untop,Units.val_mul,v.map_mul]

theorem integerOrder_apply (v : AddValuation L (WithTop ℤ)) (x : Lˣ) :
    ((integerOrder v x).toAdd : WithTop ℤ) = v x := WithTop.coe_untop _ _

variable (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A]
  [IsIntegrallyClosed A] [Algebra A L] [IsFractionRing A L]

abbrev PrimeRow (A : Type) [CommRing A] := {p : Ideal A // p.IsPrime ∧ p.height = 1}

theorem row_exists (L : Type) [Field L] [Algebra A L] [IsFractionRing A L] (p : PrimeRow A) :
    ∃ v : Lˣ →* Multiplicative ℤ, ∀ x : Lˣ,
      0 ≤ (v x).toAdd ↔ LocalFraction p.val (x : L) := by
  have := p.property.1
  obtain ⟨v,hc,hl,_⟩ := local_order p.val p.property.2 L
  refine ⟨integerOrder v,fun x => ?_⟩
  rw [← WithTop.coe_le_coe,integerOrder_apply,WithTop.coe_zero]
  refine ⟨hl _,?_⟩
  rintro ⟨r,hr,a,h⟩
  have e := congrArg v h
  rw [v.map_mul,hc.2.1 _ hr,zero_add] at e
  exact (hc.1 a).trans e.ge

omit [IsIntegrallyClosed A] in
theorem row_finite (v : PrimeRow A → Lˣ →* Multiplicative ℤ)
    (hv : ∀ p x, 0 ≤ (v p x).toAdd ↔ LocalFraction p.val (x : L)) (x : Lˣ) :
    {p | (v p x).toAdd ≠ 0}.Finite := by
  have hf (y : Lˣ) : {p | ¬ 0 ≤ (v p y).toAdd}.Finite := by
    apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    apply (LogForm.finite_poles A (y : L)).subset
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨p.property.1,p.property.2,mt (hv p y).mpr hp⟩
  apply ((hf x).union (hf x⁻¹)).subset
  intro p hp
  by_cases h : 0 ≤ (v p x).toAdd
  · right
    change ¬0 ≤ (v p x⁻¹).toAdd
    rw [map_inv,toAdd_inv]
    exact fun hn => hp (le_antisymm (neg_nonneg.mp hn) h)
  exact Or.inl h

theorem row_regular (v : PrimeRow A → Lˣ →* Multiplicative ℤ)
    (hv : ∀ p x, 0 ≤ (v p x).toAdd ↔ LocalFraction p.val (x : L))
    (x : Lˣ) (hx : ∀ p, (v p x).toAdd = 0) :
    (x : L) ∈ (algebraMap A L).range := by
  obtain ⟨_,h⟩ := LogForm.clear_poles (x : L) (1 : A) (fun p hp hh hn =>
    (hn ((hv ⟨p,hp,hh⟩ x).mp (hx _).ge)).elim)
  simpa using h

end RPH.Kummer

