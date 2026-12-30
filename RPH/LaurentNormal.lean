module

public import RPH.Power
public import RPH.RootGeometry
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization

@[expose] public section


/-! The coordinate ring is a localization of a polynomial ring.
Its normalization in any finite characteristic-zero extension is finite. -/
noncomputable section
open scoped Classical
open RPH.Laurent AddMonoidAlgebra
namespace RPH.LaurentNormal

variable {E : Type} [Field E] {s l : ℕ}

def shift (s l : ℕ) : ((Fin s ⊕ Fin l) →₀ ℕ) →+ Exponent s l where
  toFun n := toLex (toLex (fun i => (n (.inl i) : ℤ)), toLex (fun i => n (.inr i)))
  map_zero' := by rfl
  map_add' a b := by
    change ((fun i => ((a (.inl i)+b (.inl i) : ℕ) : ℤ)), fun j => a (.inr j)+b (.inr j)) =
      ((fun i => (a (.inl i) : ℤ)+(b (.inl i) : ℤ)), fun j => a (.inr j)+b (.inr j))
    simp

theorem shift_inj (s l : ℕ) : Function.Injective (shift s l) := by
  intro a b hab
  ext (i|j)
  · have h : (a (.inl i) : ℤ) = b (.inl i) :=
      congrArg (fun x : Exponent s l => ofLex (ofLex x).1 i) hab
    exact_mod_cast h
  · exact congrArg (fun x : Exponent s l => ofLex (ofLex x).2 j) hab

abbrev Pol (E : Type) [Field E] (s l : ℕ) := MvPolynomial (Fin s ⊕ Fin l) E

def embed (E : Type) [Field E] (s l : ℕ) : Pol E s l →+* RingOf E s l :=
  mapDomainRingHom E (shift s l)

theorem embed_inj (E : Type) [Field E] (s l : ℕ) : Function.Injective (embed E s l) :=
  mapDomain_injective (shift_inj s l)

theorem signed (x : Exponent s l) :
    ∃ a b : (Fin s ⊕ Fin l) →₀ ℕ,
    x + shift s l b = shift s l a ∧ ∃ t : Exponent s l, shift s l b + t = 0 := by
  let u := ofLex (ofLex x).1
  let w := ofLex (ofLex x).2
  let a := Finsupp.equivFunOnFinite.symm (Sum.elim (fun i => (u i).toNat) w)
  let b := Finsupp.equivFunOnFinite.symm (Sum.elim (fun i => (-u i).toNat) (fun _ => 0 : Fin l → ℕ))
  let t : Exponent s l := toLex (toLex (fun i => -((-u i).toNat : ℤ)), toLex 0)
  refine ⟨a,b,?_,t,?_⟩
  · apply ofLex.injective
    apply Prod.ext
    · apply ofLex.injective
      funext i
      change u i + (b (.inl i) : ℤ) = a (.inl i)
      simp [a,b]
      omega
    · apply ofLex.injective
      funext j
      change w j + b (.inr j) = a (.inr j)
      simp [a,b]
  · apply ofLex.injective
    apply Prod.ext
    · apply ofLex.injective
      funext i
      change (b (.inl i) : ℤ) + -((-u i).toNat : ℤ) = 0
      simp [b]
    · apply ofLex.injective
      funext j
      change b (.inr j) + 0 = 0
      simp [b]

theorem represent (x : RingOf E s l) :
    ∃ a b : Pol E s l, IsUnit (embed E s l b) ∧ x * embed E s l b = embed E s l a := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0,1,by simp,by simp⟩
  | add x y h k =>
    obtain ⟨a,b,hb,hx⟩ := h
    obtain ⟨c,d,hd,hy⟩ := k
    refine ⟨a*d+c*b,b*d,by rw [map_mul]; exact hb.mul hd,?_⟩
    rw [map_mul,map_add,map_mul,map_mul,← hx,← hy]
    ring
  | single x r =>
    obtain ⟨a,b,he,t,ht⟩ := signed x
    refine ⟨single a r,single b 1,?_,?_⟩
    · apply isUnit_iff_exists_inv.mpr
      refine ⟨single t 1,?_⟩
      change mapDomain (shift s l) _ * _ = _
      rw [mapDomain_single,single_mul_single,ht,one_mul,one_def]
    · change _ * mapDomain (shift s l) _ = mapDomain (shift s l) _
      rw [mapDomain_single,mapDomain_single,single_mul_single,he,mul_one]

def inverted (E : Type) [Field E] (s l : ℕ) : Submonoid (Pol E s l) :=
  (IsUnit.submonoid (RingOf E s l)).comap (embed E s l)

theorem localization (E : Type) [Field E] (s l : ℕ) :
    let _ := (embed E s l).toAlgebra
    IsLocalization (inverted E s l) (RingOf E s l) := by
  intro
  apply (isLocalization_iff _ _).mpr
  refine ⟨fun y => y.property,?_,?_⟩
  · intro z
    obtain ⟨a,b,hb,he⟩ := represent z
    exact ⟨⟨a,⟨b,hb⟩⟩,he⟩
  · intro x y h
    exact ⟨1,by rw [embed_inj E s l h]⟩

theorem factorial (E : Type) [Field E] (s l : ℕ) :
    UniqueFactorizationMonoid (RingOf E s l) := by
  let _ := (embed E s l).toAlgebra
  let _ := localization E s l
  exact UniqueFactorizationMonoid.of_isLocalization (inverted E s l) _

theorem normal (E : Type) [Field E] (s l : ℕ) : IsIntegrallyClosed (RingOf E s l) := by
  have := factorial E s l
  infer_instance

local notation "A₀" => RingOf E s l
local notation "L₀" => FractionRing (RingOf E s l)

theorem finite_closure [CharZero E] (Ω : Type) [Field Ω] [Algebra A₀ Ω] [Algebra L₀ Ω]
    [IsScalarTower A₀ L₀ Ω] [FiniteDimensional L₀ Ω] :
    Module.Finite A₀ (integralClosure A₀ Ω) := by
  have := normal E s l
  have := Power.noetherian E s l
  have : CharZero A₀ := charZero_of_injective_ringHom (algebraMap E A₀).injective
  have : CharZero L₀ := charZero_of_injective_ringHom (IsFractionRing.injective A₀ L₀)
  exact IsIntegralClosure.finite A₀ L₀ Ω _

theorem closure_normal [CharZero E] (Ω : Type) [Field Ω] [Algebra A₀ Ω] [Algebra L₀ Ω]
    [IsScalarTower A₀ L₀ Ω] [FiniteDimensional L₀ Ω] :
    IsNoetherianRing (integralClosure A₀ Ω) ∧ IsIntegrallyClosed (integralClosure A₀ Ω) ∧
      IsFractionRing (integralClosure A₀ Ω) Ω := by
  have := Power.noetherian E s l
  have := finite_closure (E := E) (s := s) (l := l) Ω
  have : IsFractionRing (integralClosure A₀ Ω) Ω :=
    IsIntegralClosure.isFractionRing_of_finite_extension A₀ L₀ Ω _
  refine ⟨IsNoetherianRing.of_finite A₀ _, ?_, this⟩
  exact (isIntegrallyClosed_iff_isIntegralClosure Ω).mpr inferInstance

theorem finite_composite [CharZero E] (Ω : Type) [Field Ω]
    [Algebra L₀ Ω] [FiniteDimensional L₀ Ω] :
    let _ := ((algebraMap L₀ Ω).comp (algebraMap A₀ L₀)).toAlgebra
    Module.Finite A₀ (integralClosure A₀ Ω) := by
  intro
  have : IsScalarTower A₀ L₀ Ω :=
    IsScalarTower.of_algebraMap_eq' (R := A₀) (S := L₀) (A := Ω) rfl
  exact finite_closure (E := E) (s := s) (l := l) Ω

/-- The finite assertion in the actual root-cover criterion. -/
theorem finite_root [CharZero E] {Q : Polynomial L₀} (hi : Irreducible Q) :
    let _ := ((AdjoinRoot.of Q).comp (algebraMap A₀ L₀)).toAlgebra
    Module.Finite A₀ (integralClosure A₀ (AdjoinRoot Q)) := by
  intro
  let _ : Fact (Irreducible Q) := ⟨hi⟩
  have : FiniteDimensional L₀ (AdjoinRoot Q) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hi.ne_zero).basis
  exact finite_composite (E := E) (s := s) (l := l) (AdjoinRoot Q)

theorem cover_iff [CharZero E] {Q : Polynomial L₀} (hi : Irreducible Q) :
    RPH.Series.EtaleCover Q ↔
      (let _ := ((AdjoinRoot.of Q).comp (algebraMap A₀ L₀)).toAlgebra
       Algebra.Etale A₀ (integralClosure A₀ (AdjoinRoot Q))) := by
  exact ⟨fun h => h.2, fun h => ⟨finite_root hi,h⟩⟩

end RPH.LaurentNormal
