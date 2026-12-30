module

public import RPH.FreeClosure
public import Mathlib.RingTheory.Localization.AsSubring
public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.FieldTheory.Galois.Infinite

@[expose] public section


/-! The Laurent ring of the power torus and its universal evaluation. -/
noncomputable section
open scoped Classical nonZeroDivisors
open MvPolynomial
namespace RPH.FreeClosure
open Coordinate

variable {s d N : ℕ}

def den (s : ℕ) : Params s ℂ := ∏ i, X i

theorem den_le (s : ℕ) : Submonoid.powers (den s) ≤ (Params s ℂ)⁰ := by
  rintro _ ⟨n,rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero
    (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr (fun i _ => X_ne_zero i)))

abbrev A (s : ℕ) := Localization.subalgebra (F s) (Submonoid.powers (den s)) (den_le s)

theorem normal (s : ℕ) : IsIntegrallyClosed (A s) := by
  have : UniqueFactorizationMonoid (A s) :=
    UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (den s)) _
  exact UniqueFactorizationMonoid.instIsIntegrallyClosed

theorem unit_variable (i : Fin s) : IsUnit (algebraMap (Params s ℂ) (A s) (X i)) := by
  have h : IsUnit (algebraMap (Params s ℂ) (A s) (den s)) :=
    IsLocalization.map_units (A s) (⟨_,Submonoid.mem_powers _⟩ : Submonoid.powers (den s))
  rw [den,map_prod,IsUnit.prod_univ_iff] at h
  exact h i

def Y (i : Fin s) : (A s)ˣ := (unit_variable i).unit

def emb (s : ℕ) : A s →ₐ[ℂ] F s := IsScalarTower.toAlgHom ℂ (A s) (F s)

theorem emb_Y (i : Fin s) : emb s (Y i) = coord i := rfl

theorem emb_inj (s : ℕ) : Function.Injective (emb s) := IsFractionRing.injective (A s) (F s)

section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

def push (f : R →ₐ[ℂ] S) : Rˣ →* Sˣ := Units.map f.toMonoidHom

@[simp] theorem push_val (f : R →ₐ[ℂ] S) (v : Rˣ) : (push f v : S) = f v := rfl

def cunit (R : Type) [CommRing R] [Algebra ℂ R] : ℂˣ →* Rˣ :=
  Units.map (algebraMap ℂ R).toMonoidHom

@[simp] theorem cunit_val (a : ℂˣ) : (cunit R a : R) = algebraMap ℂ R a := rfl

@[simp] theorem push_cunit (f : R →ₐ[ℂ] S) (a : ℂˣ) : push f (cunit R a) = cunit S a :=
  Units.ext (f.commutes a)

def atUnits (v : Fin s → Rˣ) : A s →ₐ[ℂ] R :=
  IsLocalization.Away.liftAlgHom (den s) (f := aeval fun i => (v i : R)) (by
    simp only [den,map_prod,aeval_X,IsUnit.prod_univ_iff]
    exact fun i => (v i).isUnit)

@[simp] theorem atUnits_Y (v : Fin s → Rˣ) (i : Fin s) : push (atUnits v) (Y i) = v i := by
  apply Units.ext
  change atUnits v (algebraMap (Params s ℂ) (A s) (X i)) = _
  rw [atUnits,IsLocalization.Away.liftAlgHom_apply,IsLocalization.Away.lift_eq]
  exact aeval_X _ _

theorem units_ext {f g : A s →ₐ[ℂ] R} (h : ∀ i, push f (Y i) = push g (Y i)) :
    f = g := by
  apply IsLocalization.algHom_ext (Submonoid.powers (den s))
  apply algHom_ext
  intro i
  exact congrArg Units.val (h i)

theorem push_comp (f : R →ₐ[ℂ] S) (g : A s →ₐ[ℂ] R) (w : (A s)ˣ) :
    push (f.comp g) w = push f (push g w) := rfl

variable {I : Type} [Fintype I]

def topE (d : ℕ) (x : I → R) (i : Fin d) : R :=
  aeval x (esymm I ℂ (i.val+1))

theorem topE_map (f : R →ₐ[ℂ] S) (x : I → R) :
    f ∘ topE d x = topE d (f ∘ x) := by
  funext i
  exact DFunLike.congr_fun (mapped_eval f x) _

theorem topE_perm (π : Equiv.Perm I) (x : I → R) :
    topE d (x ∘ π) = topE d x := by
  funext i
  rw [topE,← aeval_rename,rename_esymm]
  rfl

end
end RPH.FreeClosure
