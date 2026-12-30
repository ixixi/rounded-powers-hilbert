module

public import RPH.OrderedFamilyBasic

@[expose] public section


/-! The equations for FREE, PRODUCT and PAIR over each coefficient map. -/
noncomputable section
open Polynomial
namespace RPH.Ordered.Family
variable {s N : ℕ} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] {p : R[X]} {x : Fin s → A}

def Orders (p : R[X]) (s : ℕ) : Rule R s :=
  fun φ w => p.map φ = ∏ i, (X - C (w i))

def Power (N : ℕ) : Relation s := fun x y => ∀ i, y i ^ N = x i

def Reciprocal : Relation s :=
  fun w u => ∀ i, (u i)^2 + (-(w i) * (u i) + 1) = 0

def Free (p : R[X]) (s N : ℕ) : Rule R s :=
  fun φ y => Orders p s φ (fun i => y i ^ N)

def Product (p : R[X]) (s N : ℕ) (ρ : Rˣ) : Rule R s :=
  fun φ y => Free p s N φ y ∧ ∏ i, y i = φ ρ.val

def Pair (p : R[X]) (s N : ℕ) : Rule R s :=
  fun φ y => ∃ w, Orders p s φ w ∧ Reciprocal w (fun i => y i ^ N)

theorem ordering (h : Represents p x) : Models (Orders p s) x := by
  refine ⟨?_,h.2⟩
  intro B _ _ f
  have e : f.toRingHom.comp (algebraMap R A) = algebraMap R B := RingHom.ext f.commutes
  have H := congrArg (Polynomial.map f.toRingHom) h.1
  simp only [map_map,e,Polynomial.map_prod,Polynomial.map_sub,map_X,map_C] at H
  exact H

theorem power {a : Fin s → R} (h : Kummer.Represents a N x) :
    Models (over (Power N) a) x := by
  refine ⟨?_,h.2⟩
  intro B _ _ f i
  change f (x i) ^ N = algebraMap R B (a i)
  rw [← map_pow,h.1,f.commutes]

theorem quadratic {w : Fin s → R} (h : Lifts.Represents (fun i => splitPair (w i)) x) :
    Models (over Reciprocal w) x := by
  constructor
  · intro B _ _ f i
    have e := congrArg f (h.1 i)
    rw [← aeval_algHom_apply,map_zero] at e
    simp only [splitPair,map_add,map_neg,map_mul,map_one,map_pow,aeval_C,aeval_X] at e
    exact e
  intro B _ _ z hq
  apply h.2
  intro i
  simp only [splitPair,map_add,map_neg,map_mul,map_one,map_pow,aeval_C,aeval_X]
  exact hq i

theorem reciprocal_unit {w u : Fin s → B} (h : Reciprocal w u) (i) : IsUnit (u i) := by
  refine isUnit_iff_exists_inv.mpr ⟨w i - u i,?_⟩
  linear_combination -h i

theorem reciprocal_unique (B : Type) [CommRing B] (w v u : Fin s → B)
    (h : Reciprocal w u) (g : Reciprocal v u) : w = v := by
  funext i
  apply (reciprocal_unit h i).mul_right_cancel
  linear_combination g i - h i

theorem power_unique (N : ℕ) (B : Type) [CommRing B] (w v u : Fin s → B)
    (h : Power N w u) (g : Power N v u) : w = v :=
  funext fun i => (h i).symm.trans (g i)

theorem follows_power {F : Rule R s} (φ : R →+* B) (y : Fin s → B) :
    follows F (Power N) φ y ↔ F φ (fun i => y i ^ N) := by
  constructor
  · rintro ⟨w,hw,h⟩
    rw [show (fun i => y i ^ N) = w from funext h]
    exact hw
  · exact fun h => ⟨_,h,fun _ => rfl⟩

theorem pair_iff {K : Type} [Field K] (φ : R →+* K) (y : Fin s → K) :
    Pair p s N φ y ↔ (∀ i, y i ^ N ≠ 0) ∧
      Orders p s φ (fun i => y i ^ N + (y i ^ N)⁻¹) := by
  constructor
  · rintro ⟨w,hw,h⟩
    have hn : ∀ i, y i ^ N ≠ 0 := fun i => (reciprocal_unit h i).ne_zero
    refine ⟨hn,?_⟩
    suffices w = fun i => y i ^ N + (y i ^ N)⁻¹ by rw [← this]; exact hw
    funext i
    apply mul_right_cancel₀ (hn i)
    have he : (y i ^ N)^2 + (-(w i) * (y i ^ N) + 1) = 0 := h i
    rw [add_mul,inv_mul_cancel₀ (hn i)]
    linear_combination -he
  · rintro ⟨hn,h⟩
    refine ⟨_,h,fun i => ?_⟩
    dsimp
    rw [neg_mul,add_mul,inv_mul_cancel₀ (hn i)]
    ring

end RPH.Ordered.Family
