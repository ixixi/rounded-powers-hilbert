module

public import RPH.Box
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section


/-! The full Laurent box. Its affine degrees have no separate cutoff. -/
noncomputable section
open RPH.Laurent
open scoped Classical
namespace RPH.Box
variable {s l L B : ℕ}

abbrev Face (s : ℕ) := Fin s × Bool

def forms (L : ℕ) (i : Face s) : Exponent s l →+ ℤ := facet L i.1 i.2
def tor (x : Exponent s l) : Fin s → ℤ := ofLex (ofLex x).1
def aff (x : Exponent s l) : Fin l → ℕ := ofLex (ofLex x).2
def point (u : Fin s → ℤ) (I : Fin l → ℕ) : Exponent s l :=
  toLex (toLex u, toLex I)
def deg (I : Fin l → ℕ) : ℕ := ∑ i, I i

theorem point_eq (x : Exponent s l) : point (tor x) (aff x) = x := rfl

theorem ext {x y : Exponent s l} (hu : tor x = tor y) (hi : aff x = aff y) : x = y := by
  rw [← point_eq x, ← point_eq y, hu, hi]

theorem form_eq (L : ℕ) (x : Exponent s l) (j : Fin s) (b : Bool) :
    forms L (j,b) x = (if b then tor x j else -tor x j) + (L * deg (aff x) : ℕ) := by
  change (if b then tor x j else -tor x j) + (L : ℤ) * (∑ i, (aff x i : ℤ)) = _
  rw [deg,Nat.cast_mul,Nat.cast_sum]

def ints (s r : ℕ) : Finset (Fin s → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (- (r : ℤ)) r

def nats (l r : ℕ) : Finset (Fin l → ℕ) :=
  Fintype.piFinset fun _ => Finset.range (r+1)

def degrees (l L B : ℕ) : Finset (Fin l → ℕ) :=
  (nats l B).filter fun I => L * deg I ≤ B

def slice (s L B : ℕ) (I : Fin l → ℕ) : Finset (Exponent s l) :=
  (ints s (B - L * deg I)).image fun u => point u I

def region (s l L B : ℕ) : Finset (Exponent s l) :=
  (degrees l L B).biUnion (slice s L B)

theorem mem_nats (I : Fin l → ℕ) (B : ℕ) : I ∈ nats l B ↔ ∀ i, I i ≤ B := by
  simp [nats,Fintype.mem_piFinset]

theorem mem_ints (u : Fin s → ℤ) (B : ℕ) : u ∈ ints s B ↔ ∀ j, |u j| ≤ B := by
  simp [ints,Fintype.mem_piFinset,abs_le]

theorem mem_degrees (hL : 0 < L) (I : Fin l → ℕ) : I ∈ degrees l L B ↔ L * deg I ≤ B := by
  rw [degrees,Finset.mem_filter,mem_nats]
  refine and_iff_right_of_imp fun h i => ?_
  exact le_trans (Finset.single_le_sum (f := I) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)) ((Nat.le_mul_of_pos_left (deg I) hL).trans h)

theorem region_eq (hL : 0 < L) (hs : 0 < s) (x : Exponent s l) :
    x ∈ region s l L B ↔ ∀ i, forms L i x ≤ B := by
  rw [region,Finset.mem_biUnion]
  constructor
  · rintro ⟨I,hI,h⟩ ⟨j,b⟩
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
    rw [form_eq]
    change (if b then u j else -u j) + (L*deg I : ℕ) ≤ (B : ℤ)
    have := (mem_degrees hL I).mp hI
    have hh := abs_le.mp ((mem_ints _ _).mp hu j)
    split <;> omega
  · intro h
    have hi (j : Fin s) : |tor x j| + (L*deg (aff x) : ℕ) ≤ (B : ℤ) := by
      have h₁ := h (j,true)
      have h₂ := h (j,false)
      simp only [form_eq, ite_true, Bool.false_eq_true, ite_false] at h₁ h₂
      rw [abs_eq_max_neg,← max_add_add_right]
      exact max_le h₁ h₂
    have ht := hi ⟨0,hs⟩
    have hh : L*deg (aff x) ≤ B := by have := abs_nonneg (tor x ⟨0,hs⟩); omega
    refine ⟨aff x, (mem_degrees hL _).mpr hh, Finset.mem_image.mpr ⟨tor x,
      (mem_ints _ _).mpr fun j => ?_, rfl⟩⟩
    have := hi j
    omega

theorem card_ints (s r : ℕ) : (ints s r).card = (2*r+1)^s := by
  simp only [ints,Fintype.card_piFinset,Int.card_Icc,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin]
  congr 1
  omega

theorem card_nats (l r : ℕ) : (nats l r).card = (r+1)^l := by
  simp [nats]

theorem card_slice (s L B : ℕ) (I : Fin l → ℕ) :
    (slice s L B I).card = (2*(B-L*deg I)+1)^s := by
  rw [slice,Finset.card_image_of_injective,card_ints]
  exact fun _ _ h => congrArg tor h

theorem card_region (s l L B : ℕ) : (region s l L B).card =
    ∑ I ∈ degrees l L B, (2*(B-L*deg I)+1)^s := by
  rw [region,Finset.card_biUnion]
  · simp_rw [card_slice]
  · intro I _ J _ hne
    rw [Function.onFun,Finset.disjoint_left]
    intro x hx hy
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,_,he⟩ := Finset.mem_image.mp hy
    exact hne (congrArg aff he.symm)

end RPH.Box
