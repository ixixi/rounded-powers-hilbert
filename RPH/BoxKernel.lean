module

public import RPH.BoxMap

@[expose] public section


/-! The kernel and the common image of the denominator-clearing presentation. -/
noncomputable section
open RPH.Laurent Module Filter
open scoped Classical Topology
namespace RPH.Box

structure Data (s l : ℕ) (E J Ω : Type) [Field E] [Fintype J] [Field Ω]
    [Algebra (FractionRing (RingOf E s l)) Ω] where
  b : Basis J (FractionRing (RingOf E s l)) Ω
  ζ : Ω
  F : RingOf E s l
  a : ℕ
  A : J → RingOf E s l
  prime : Prime F
  indiv : ∃ j, ¬F ∣ A j
  clear : algebraMap _ (FractionRing (RingOf E s l)) (F^a) • ζ =
    ∑ j, algebraMap _ (FractionRing (RingOf E s l)) (A j) • b j

namespace Data
variable {s l L B : ℕ} {E J Ω : Type} [Field E] [Fintype J] [Field Ω]
  [Algebra (FractionRing (RingOf E s l)) Ω]
  (D : Data s l E J Ω)
local notation "R₀" => RingOf E s l

def P := relation D.F D.a D.A
def c (L : ℕ) := corrections L D.P
def middle (L B : ℕ) := corrected l L B (D.c L)

theorem max_support (L : ℕ) : RowMax (forms L) D.P (D.c L) :=
  maximum L D.P ⟨none,pow_ne_zero _ D.prime.ne_zero⟩

theorem point_le (L : ℕ) :
    ∃ μ : Exponent s l, ∀ i, forms L i μ ≤ D.c L i := by
  obtain ⟨μ,hμ⟩ := Finsupp.support_nonempty_iff.mpr
    (show (D.P none).coeff ≠ 0 from fun e => pow_ne_zero D.a D.prime.ne_zero
      (AddMonoidAlgebra.ext e))
  exact ⟨μ,fun i => (D.max_support L).1 i none μ hμ⟩

theorem middle_ratio (hs : 0 < s) (hL : 0 < L) :
    Tendsto (fun B => ((D.middle L B).card : ℝ) / (region s l L B).card) atTop (𝓝 1) := by
  obtain ⟨μ,hμ⟩ := D.point_le L
  exact ratio _ hs hL hμ

theorem restriction (hs : 0 < s) (hL : 0 < L) (B : ℕ) (u : R₀) :
    (∀ i, (u * D.P i).coeff.support ⊆ region s l L B) ↔
      u.coeff.support ⊆ D.middle L B :=
  allowed_iff D.P (D.max_support L) hs hL B u

def relationMap (hs : 0 < s) (hL : 0 < L) (B : ℕ) :
    Space E (D.middle L B) →ₗ[E] domain E J (region s l L B) where
  toFun u i := ⟨u.val * D.P i,(D.restriction hs hL B _).mpr u.property i⟩
  map_add' u v := by
    funext i
    exact Subtype.ext (add_mul _ _ _)
  map_smul' c v := by
    funext i
    exact Subtype.ext (smul_mul_assoc _ _ _)

theorem relationMap_injective (hs : 0 < s) (hL : 0 < L) (B : ℕ) :
    Function.Injective (D.relationMap hs hL B) := by
  intro u v e
  apply Subtype.ext
  exact mul_right_cancel₀ (pow_ne_zero D.a D.prime.ne_zero)
    (congrArg (fun x : domain E J (region s l L B) => (x none).val) e)

variable [Algebra E Ω] [IsScalarTower E (FractionRing (RingOf E s l)) Ω]

def projection (L B : ℕ) := boxMap D.b D.ζ (region s l L B)

theorem kernel (hs : 0 < s) (hL : 0 < L) (B : ℕ) :
    LinearMap.ker (D.projection L B) = LinearMap.range (D.relationMap hs hL B) := by
  ext x
  rw [LinearMap.mem_ker,projection,kernel_box _ _ D.prime D.a D.A D.indiv D.clear]
  constructor
  · rintro ⟨u,hu⟩
    have h : u.coeff.support ⊆ D.middle L B := by
      refine (D.restriction hs hL B _).mp fun i => ?_
      rw [P,← hu i]
      exact (x i).property
    exact ⟨⟨u,h⟩,funext fun i => Subtype.ext (hu i).symm⟩
  · rintro ⟨u,rfl⟩
    exact ⟨u.val,fun _ => rfl⟩

theorem kernel_rank (hs : 0 < s) (hL : 0 < L) (B : ℕ) :
    finrank E (LinearMap.ker (D.projection L B)) = (D.middle L B).card := by
  rw [D.kernel hs hL,LinearMap.finrank_range_of_inj (D.relationMap_injective hs hL B),dimension]

theorem image_rank (hs : 0 < s) (hL : 0 < L) (B : ℕ) :
    finrank E (LinearMap.range (D.projection L B)) + (D.middle L B).card =
    (Fintype.card J + 1) * (region s l L B).card := by
  rw [← D.kernel_rank hs hL,LinearMap.finrank_range_add_finrank_ker]
  change finrank E (Rows E (fun _ : Option J => region s l L B)) = _
  rw [rows_rank,Finset.sum_const,smul_eq_mul,Finset.card_univ,Fintype.card_option]

theorem dimension_ratio (hs : 0 < s) (hL : 0 < L) :
    Tendsto (fun B => (finrank E (LinearMap.ker (D.projection L B)) : ℝ) /
      finrank E (Space E (region s l L B))) atTop (𝓝 1) := by
  simp_rw [D.kernel_rank hs hL,dimension]
  exact D.middle_ratio hs hL

end Data
end RPH.Box
