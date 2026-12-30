module

public import RPH.KummerDivisor
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.RingTheory.Norm.Basic

@[expose] public section


/-! A model-free way to obtain separating integer-valued homomorphisms
on a finitely generated function field, using the norm to a rational
function field in one variable. -/
noncomputable section
open scoped Classical
open IntermediateField Multiplicative
namespace RPH.Kummer
variable {L C : Type} [Field L] [Field C] [Algebra C L]

theorem rational_chart [Algebra.EssFiniteType C L] {x : L}
    (hx : Transcendental C x) :
    ∃ (T : IntermediateField C L) (f : RatFunc T →ₐ[T] L),
      f RatFunc.X = x ∧ Module.Finite f.fieldRange L := by
  have h : AlgebraicIndepOn C id ({x} : Set L) :=
    (algebraicIndependent_singleton_iff (⟨x,rfl⟩ : ({x} : Set L))).mpr hx
  obtain ⟨B,hxB,hB⟩ := exists_isTranscendenceBasis_superset h
  let i : B := ⟨x,hxB rfl⟩
  let S : Set L := Subtype.val '' ({i}ᶜ : Set B)
  let T := adjoin C S
  have ht : Transcendental T x :=
    IntermediateField.transcendental_adjoin_iff.mpr
      (hB.1.transcendental_adjoin (i := i) (by simp))
  let f : RatFunc T →ₐ[T] L := IsFractionRing.liftAlgHom (transcendental_iff_injective.mp ht)
  have fx : f RatFunc.X = x := by
    rw [← RatFunc.algebraMap_X]
    unfold f
    rw [IsFractionRing.liftAlgHom_apply,IsFractionRing.lift_algebraMap]
    exact Polynomial.aeval_X _
  refine ⟨T,f,fx,?_⟩
  let A := adjoin C (Set.range (Subtype.val : B → L))
  let R := f.fieldRange.restrictScalars C
  have ha : Algebra.IsAlgebraic A L :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mpr hB.isAlgebraic
  have he : A ≤ R := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨j,rfl⟩
    by_cases hj : j = i
    · subst j
      exact (show x ∈ f.fieldRange from ⟨_,fx⟩)
    let a : T := ⟨j,subset_adjoin C S ⟨j,hj,rfl⟩⟩
    exact f.fieldRange.algebraMap_mem a
  let _ : Algebra A R := (inclusion he).toRingHom.toAlgebra
  have : IsScalarTower A R L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsAlgebraic R L := Algebra.IsAlgebraic.tower_top (K := A) R
  have : Algebra.EssFiniteType R L := Algebra.EssFiniteType.of_comp C R L
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic (F := R)

def degreeOrder (T : Type) [Field T] : (RatFunc T)ˣ →* Multiplicative ℤ where
  toFun x := ofAdd (RatFunc.intDegree (x : RatFunc T))
  map_one' := by rw [Units.val_one,RatFunc.intDegree_one,ofAdd_zero]
  map_mul' x y := by rw [Units.val_mul,RatFunc.intDegree_mul x.ne_zero y.ne_zero,ofAdd_add]

def normOrder {T : Type} [Field T] [Algebra T L] (f : RatFunc T →ₐ[T] L) :
    Lˣ →* Multiplicative ℤ :=
  (degreeOrder T).comp (Units.map (f.equivFieldRange.symm.toAlgHom.toMonoidHom.comp
    (Algebra.norm f.fieldRange)))

theorem normOrder_ne {T : Type} [Field T] [Algebra T L] (f : RatFunc T →ₐ[T] L)
    [Module.Finite f.fieldRange L] (x : Lˣ) (hx : f RatFunc.X = x) :
    normOrder f x ≠ 1 := by
  let a := f.equivFieldRange RatFunc.X
  have ha : algebraMap f.fieldRange L a = x := hx
  let u : (RatFunc T)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  have he : Units.map (f.equivFieldRange.symm.toAlgHom.toMonoidHom.comp
      (Algebra.norm f.fieldRange)) x = u ^ Module.finrank f.fieldRange L := by
    apply Units.ext
    change f.equivFieldRange.symm (Algebra.norm f.fieldRange (x : L)) = _
    rw [← ha,Algebra.norm_algebraMap,map_pow,Units.val_pow_eq_pow_val]
    unfold a
    rw [AlgEquiv.symm_apply_apply]
    rfl
  unfold normOrder
  rw [MonoidHom.comp_apply,he,map_pow]
  intro h1
  have e : (degreeOrder T u).toAdd = 1 := RatFunc.intDegree_X
  have h2 := congrArg Multiplicative.toAdd h1
  rw [toAdd_pow,e,toAdd_one,nsmul_eq_mul,mul_one] at h2
  exact (Nat.ne_of_gt (Module.finrank_pos (R := f.fieldRange) (M := L))) (by exact_mod_cast h2)

def detectors (L : Type) [Field L] :
    Lˣ →* Multiplicative ((Lˣ →* Multiplicative ℤ) → ℤ) where
  toFun x := ofAdd (fun v => (v x).toAdd)
  map_one' := by simp; rfl
  map_mul' x y := by simp [← ofAdd_add]; rfl

theorem detectors_kernel (C : Type) [Field C] [IsAlgClosed C] [Algebra C L]
    [Algebra.EssFiniteType C L] : constantKernel (detectors L) C := by
  intro x hx
  by_contra h
  have ht : Transcendental C (x : L) := by
    intro ha
    have hm := mem_algebraicClosure_iff.mpr ha
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure C L),
      mem_bot] at hm
    exact h hm
  obtain ⟨T,f,he,hf⟩ := rational_chart ht
  exact normOrder_ne f x he (Multiplicative.toAdd.injective
    (congrFun (congrArg Multiplicative.toAdd hx) (normOrder f)))


theorem finite_powers (C : Type) [Field C] [IsAlgClosed C] [CharZero C] [CharZero L]
    [Algebra C L] [Algebra.EssFiniteType C L] {s : ℕ} (t : Lattice s →* Lˣ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧
      ((∀ n : ℕ, 0 < n → maximal t n) ↔
       ∀ p ∈ P, ∀ u : Fin s → Fin p, (∃ i, (u i).val ≠ 0) →
        ¬ ∃ y : Lˣ, t (ofAdd (residue u)) = y^p) := by
  have hd := detectors_kernel (L := L) C
  have eq (p : ℕ) (hp : p.Prime) : test t (detectors L) p ↔
      ∀ u : Fin s → Fin p, (∃ i, (u i).val ≠ 0) →
        ¬ ∃ y : Lˣ, t (ofAdd (residue u)) = y^p := by
    exact forall_congr' fun u => forall_congr' fun _ =>
      not_congr (power_iff (detectors L) C hd _ hp.pos).symm
  rcases alternatives t (detectors L) C hd with ⟨_,_,_,_,h⟩ | ⟨f,_,h⟩
  · refine ⟨{2}, by simp [Nat.prime_two], ?_⟩
    have hn := h 2 (by decide)
    constructor
    · exact fun hm => (hn (hm 2 (by decide))).elim
    intro ht
    exfalso
    exact hn ((maximal_iff C _ (by decide : 0 < 2)).mpr
      ((test_iff t _ C hd (by decide : 0 < 2)).mp
        ((eq _ Nat.prime_two).mpr (ht _ (by simp)))))
  exact ⟨_,fun _ hp => (Nat.mem_primeFactors.mp hp).1, h.trans
    (forall_congr' fun p => forall_congr' fun hp => eq p (Nat.mem_primeFactors.mp hp).1)⟩

end RPH.Kummer
