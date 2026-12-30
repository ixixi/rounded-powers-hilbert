module

public import RPH.SplitCharts
public import RPH.SplitDescent
public import Mathlib.RingTheory.Etale.Pi

@[expose] public section


/-! The comparison input is at the level of isomorphism classes over an
arbitrary connected complex affine base. The torus calculation and all
changes of coefficient field are separate deductions below. -/
noncomputable section
open scoped Classical TensorProduct
open RPH.Laurent
namespace RPH.Splitting

structure Sheets (G : Type) [Group G] where
  carrier : Type
  finite : Fintype carrier
  action : G →* Equiv.Perm carrier

namespace Sheets
variable {G : Type} [Group G]

def Matches (A B : Sheets G) : Prop :=
  ∃ e : A.carrier ≃ B.carrier, ∀ γ x, e (A.action γ x) = B.action γ (e x)

def constant (G ι : Type) [Group G] [Fintype ι] : Sheets G := ⟨ι,inferInstance,1⟩

def restrict (A : Sheets G) (f : G →* G) : Sheets G :=
  ⟨A.carrier,A.finite,A.action.comp f⟩

theorem match_constant {A B D : Sheets G} {f : G →* G}
    (hp : A.Matches (D.restrict f)) (ht : ∀ γ, D.action (f γ) = 1)
    (hc : B.Matches (let _ := D.finite; constant G D.carrier)) :
    A.Matches B := by
  obtain ⟨e,he⟩ := hp
  obtain ⟨g,hg⟩ := hc
  let e' : A.carrier ≃ D.carrier := e
  let g' : B.carrier ≃ D.carrier := g
  have he' (γ : G) (x : A.carrier) : e' (A.action γ x) = D.action (f γ) (e' x) := he γ x
  have hg' (γ : G) (x : B.carrier) : g' (B.action γ x) = g' x := hg γ x
  refine ⟨e'.trans g'.symm,fun γ a => g'.injective ?_⟩
  rw [hg',Equiv.trans_apply,Equiv.trans_apply,g'.apply_symm_apply,g'.apply_symm_apply,he',ht]
  rfl

end Sheets

section BaseChange
variable {R S : Type} [CommRing R] [CommRing S] (B : Type) [CommRing B] [Algebra R B]
    (j : R →+* S)

/-- Keep the source and target scalar actions distinct for self-maps. -/
def Pull :=
  let _ := j.toAlgebra
  S ⊗[R] B

instance pullRing : CommRing (Pull B j) := by
  let _ := j.toAlgebra
  exact (inferInstance : CommRing (S ⊗[R] B))

instance pullAlgebra : Algebra S (Pull B j) := by
  let _ := j.toAlgebra
  exact (inferInstance : Algebra S (S ⊗[R] B))

instance pullFinite [Module.Finite R B] : Module.Finite S (Pull B j) := by
  let _ := j.toAlgebra
  exact (inferInstance : Module.Finite S (S ⊗[R] B))

instance pullEtale [Algebra.Etale R B] : Algebra.Etale S (Pull B j) := by
  let _ := j.toAlgebra
  exact (inferInstance : Algebra.Etale S (S ⊗[R] B))

theorem trivial_of_pull {ι : Type} (h : Nonempty (Pull B j ≃ₐ[S] (ι → S))) :
    Trivial B j ι := h
end BaseChange

/-- The isomorphism-level consequences of Riemann existence and
classification of finite covering spaces by monodromy. The algebra
of a pullback is a tensor product. -/
structure ComparisonData {R X : Type} [CommRing R] [Algebra ℂ R]
    [TopologicalSpace X] (ev : X → R →ₐ[ℂ] ℂ) (x : X) where
  mon : ∀ (B : Type) [CommRing B] [Algebra R B] [Module.Finite R B] [Algebra.Etale R B],
    Sheets (FundamentalGroup X x)
  constant : ∀ (ι : Type) [Fintype ι],
    (mon (ι → R)).Matches (Sheets.constant _ ι)
  pullback : ∀ (B : Type) [CommRing B] [Algebra R B] [Module.Finite R B] [Algebra.Etale R B]
      (a : R →ₐ[ℂ] R) (f : C(X,X)) (hf : f x = x),
      (∀ y, ev (f y) = (ev y).comp a) →
      (mon (Pull B a.toRingHom)).Matches ((mon B).restrict (FundamentalGroup.mapOfEq f hf))
  reflect : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
      [Module.Finite R A] [Module.Finite R B] [Algebra.Etale R A] [Algebra.Etale R B],
      (mon A).Matches (mon B) → Nonempty (A ≃ₐ[R] B)

/-- External input COMP, without any specified torus, lattice, power,
finite extension or polynomial. -/
def Comparison : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (X : Type) [TopologicalSpace X] [PathConnectedSpace X]
    (ev : X → R →ₐ[ℂ] ℂ) (x : X), PointChart ev → Nonempty (ComparisonData ev x)

variable {s l : ℕ}

theorem comparison_trivial {R X : Type} [CommRing R] [Algebra ℂ R]
    [TopologicalSpace X] {ev : X → R →ₐ[ℂ] ℂ} {x : X}
    (d : ComparisonData ev x) (B : Type) [CommRing B] [Algebra R B]
    [Module.Finite R B] [Algebra.Etale R B]
    (a : R →ₐ[ℂ] R) (f : C(X,X)) (hf : f x = x) (he : ∀ y, ev (f y) = (ev y).comp a)
    (ht : ∀ γ, (d.mon B).action (FundamentalGroup.mapOfEq f hf γ) = 1) :
    Trivial B a.toRingHom (d.mon B).carrier := by
  let _ := (d.mon B).finite
  have hp := d.pullback B a f hf he
  have hc := d.constant (d.mon B).carrier
  exact trivial_of_pull B a.toRingHom (d.reflect (Pull B a.toRingHom) ((d.mon B).carrier → R)
    (Sheets.match_constant hp ht hc))

/-- Simultaneous trivialization of all sheets, including disconnected covers. -/
theorem complex_trivial (h : Comparison) (B : Type) [CommRing B]
    [Algebra (RingOf ℂ s l) B] [Module.Finite (RingOf ℂ s l) B] [Algebra.Etale (RingOf ℂ s l) B] :
    ∃ n : ℕ, 0 < n ∧ ∃ ι : Type, Finite ι ∧ Trivial B (raise ℂ s l n) ι := by
  have := Power.finite_type ℂ s l
  have := connected s l
  obtain ⟨d⟩ := h (RingOf ℂ s l) (Space s l) point (origin s l) (point_chart s l)
  let _ := (d.mon B).finite
  obtain ⟨n,hn,ht⟩ := trivial_action (d.mon B).action
  exact ⟨n,hn,(d.mon B).carrier,inferInstance,comparison_trivial d B
    (powerAlg s l n) (powerMap s l n) (power_origin s l n) (power_point n) ht⟩

/-- The full product decomposition over the specified algebraically
closed extension of the original coefficient field. -/
theorem geometric_trivial (h : Comparison) {E F : Type} [Field E] [Field F]
    [Countable F] [CharZero F] [IsAlgClosed F] (j : E →+* F)
    (B : Type) [CommRing B] [Algebra (RingOf E s l) B]
    [Module.Finite (RingOf E s l) B] [Algebra.Etale (RingOf E s l) B] :
    ∃ n : ℕ, 0 < n ∧ ∃ ι : Type, Finite ι ∧ Trivial B (power s l j n) ι := by
  obtain ⟨k,_⟩ := GenericFields.extend (algebraMap ℚ F) (algebraMap ℚ ℂ)
  let _ := (scalar s l (k.comp j)).toAlgebra
  obtain ⟨n,hn,ι,hι,ht⟩ :=
    complex_trivial (s := s) (l := l) h (RingOf ℂ s l ⊗[RingOf E s l] B)
  refine ⟨n,hn,ι,hι,descend_trivial k (power s l j n) ?_⟩
  rw [scalar_power]
  exact trivial_comp _ _ ht

end RPH.Splitting
