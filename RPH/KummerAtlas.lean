module

public import RPH.KummerModel

@[expose] public section


/-! The principal-divisor version of the finite Kummer criterion. -/
noncomputable section
open Multiplicative RPH.DivisorOrder
open scoped Classical
namespace RPH.Kummer
variable {I L : Type} [Field L] (C : Type) [Field C] [IsAlgClosed C]
  [CharZero C] [CharZero L] [Algebra C L] [Algebra.EssFiniteType C L]

abbrev AtlasRow (b : I → L) := Σ i : I → Bool, PrimeRow (modelRing C (signed b i))

omit [IsAlgClosed C] [CharZero C] in
theorem atlas_exists [Finite I] {b : I → L} (hb : IsTranscendenceBasis C b) :
    ∃ D : Lˣ →* Multiplicative (AtlasRow C b → ℤ),
      (∀ x : Lˣ, {p | (D x).toAdd p ≠ 0}.Finite) ∧
      (∀ x : Lˣ, D x = 1 → ∀ i, (x : L) ∈ modelRing C (signed b i)) ∧
      ∀ (p : AtlasRow C b) (x : Lˣ), 0 ≤ (D x).toAdd p ↔ LocalFraction p.2.val (x : L) := by
  let R := fun i => modelRing C (signed b i)
  have hm := fun i => model_properties C (signed_basis C hb i)
  have : ∀ i, IsNoetherianRing (R i) := fun i => (hm i).1
  have : ∀ i, IsIntegrallyClosed (R i) := fun i => (hm i).2.1
  have : ∀ i, IsFractionRing (R i) L := fun i => (hm i).2.2
  choose v hv using fun i => row_exists (R i) L
  let D : Lˣ →* Multiplicative (AtlasRow C b → ℤ) :=
    { toFun := fun x => ofAdd (fun p => (v p.1 p.2 x).toAdd)
      map_one' := by
        apply Multiplicative.toAdd.injective
        funext p
        exact congrArg Multiplicative.toAdd (map_one (v p.1 p.2))
      map_mul' := by
        intro x y
        apply Multiplicative.toAdd.injective
        funext p
        exact congrArg Multiplicative.toAdd (map_mul (v p.1 p.2) x y) }
  refine ⟨D,?_,?_,fun p => hv p.1 p.2⟩
  · intro x
    have h := Set.finite_univ.sigma (fun (i : I → Bool) _ => row_finite (R i) (v i) (hv i) x)
    exact h.subset (fun p hp => ⟨Set.mem_univ _,hp⟩)
  intro x hx i
  obtain ⟨y,hy⟩ := row_regular (R i) (v i) (hv i) x
    (fun p => congrFun (congrArg Multiplicative.toAdd hx) ⟨i,p⟩)
  exact hy ▸ y.property

end RPH.Kummer

