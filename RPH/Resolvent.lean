module

public import RPH.Torus
public import Mathlib.Data.Set.Card

@[expose] public section


/-! Recovery of the full permutation image by subset resolvents.
The finite étale comparison and construction/height estimates of the
resolvents are separate inputs. -/
noncomputable section
open Polynomial Filter
namespace RPH
open Equiv
variable {k : ℕ} {K L : Type} [Field K] [Field L]

abbrev Absolute (K : Type) [Field K] := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K

def rootAction (P : Polynomial K) (σ : Absolute K) : Perm (RootSpace P) where
  toFun x := ⟨σ x.val, rootSet_mapsTo σ.toAlgHom x.property⟩
  invFun x := ⟨σ.symm x.val, rootSet_mapsTo σ.symm.toAlgHom x.property⟩
  left_inv _ := Subtype.ext (σ.symm_apply_apply _)
  right_inv _ := Subtype.ext (σ.apply_symm_apply _)

def genericImage (P : Polynomial K) : Set (Perm (RootSpace P)) := Set.range (rootAction P)

def specialImage {P : Polynomial K} {Q : Polynomial L} (e : RootSpace P ≃ RootSpace Q) :
    Set (Perm (RootSpace P)) := Set.range (fun τ : Absolute L =>
      (e.trans (rootAction Q τ)).trans e.symm)

theorem special_one {P : Polynomial K} {Q : Polynomial L} (e : RootSpace P ≃ RootSpace Q) :
    1 ∈ specialImage e := by
  refine ⟨1, ?_⟩
  ext x
  change ((e.symm (e x)).val) = x.val
  rw [e.symm_apply_apply]

theorem action_of_equal {P : Polynomial K} {Q : Polynomial L} (e : RootSpace P ≃ RootSpace Q)
    (h : genericImage P = specialImage e) : SameAction P Q := by
  refine ⟨e, ?_, ?_⟩
  · intro σ
    have hs : rootAction P σ ∈ specialImage e := h ▸ (show rootAction P σ ∈ genericImage P from ⟨_,rfl⟩)
    obtain ⟨τ,hτ⟩ := hs
    refine ⟨τ, fun x => ?_⟩
    change (e (rootAction P σ x)).val = (rootAction Q τ (e x)).val
    rw [← hτ, Equiv.trans_apply, Equiv.trans_apply, e.apply_symm_apply]
  · intro τ
    have hs : (e.trans (rootAction Q τ)).trans e.symm ∈ genericImage P := by
      rw [h]; exact ⟨τ,rfl⟩
    obtain ⟨σ,hσ⟩ := hs
    refine ⟨σ, fun x => ?_⟩
    change (e (rootAction P σ x)).val = (rootAction Q τ (e x)).val
    rw [hσ, Equiv.trans_apply, Equiv.trans_apply, e.apply_symm_apply]

/-- Orderings are labeled by permutations from one reference ordering. -/
def Stable {α : Type} (G A : Set (Perm α)) : Prop :=
  ∀ g ∈ G, ∀ x ∈ A, g * x ∈ A

theorem stable_self {P : Polynomial K} {Q : Polynomial L} (e : RootSpace P ≃ RootSpace Q) :
    Stable (specialImage e) (specialImage e) := by
  rintro _ ⟨τ,rfl⟩ _ ⟨ρ,rfl⟩
  refine ⟨τ * ρ, ?_⟩
  apply Equiv.ext
  intro x
  rw [Perm.mul_apply]
  simp only [Equiv.trans_apply, e.apply_symm_apply]
  rfl

theorem stable_size {α : Type} [Finite α] {G A : Set (Perm α)}
    (hne : A.Nonempty) (hs : Stable G A) : G.ncard ≤ A.ncard := by
  obtain ⟨x,hx⟩ := hne
  exact Set.ncard_le_ncard_of_injOn (fun g => g * x)
    (fun g hg => hs g hg x hx) (mul_left_injective x).injOn

/-- The two root tests required of the order-j subset resolvent. -/
def Detects {F : Family k K} {z : Fin k → ℤ}
    (e : RootSpace (generic F) ≃ RootSpace (specialize F z))
    (j : ℕ) (R : Family k K) : Prop :=
  (∀ y, (generic R).IsRoot y → ∃ A, A.ncard = j ∧ Stable (genericImage (generic F)) A) ∧
    (∀ A : Set (Perm (RootSpace (generic F))), A.ncard = j → Stable (specialImage e) A →
      ∃ y, (specialize R z).IsRoot y)

theorem resolvent_of_drop {F : Family k K} {z : Fin k → ℤ}
    (e : RootSpace (generic F) ≃ RootSpace (specialize F z))
    (hi : specialImage e ⊆ genericImage (generic F))
    (hd : ¬ SameAction (generic F) (specialize F z))
    {R : Family k K} (h : Detects e (specialImage e).ncard R) :
    (∀ y, ¬(generic R).IsRoot y) ∧ ∃ y, (specialize R z).IsRoot y := by
  classical
  have hlt := Set.ncard_lt_ncard (show specialImage e ⊂ genericImage (generic F) from
    ⟨hi, fun h' => hd (action_of_equal e (Set.Subset.antisymm h' hi))⟩)
  refine ⟨?_, h.2 _ rfl (stable_self e)⟩
  intro y hy
  obtain ⟨A,ha,hs⟩ := h.1 y hy
  have hne : A.Nonempty := by
    rw [← Set.ncard_pos, ha, Set.ncard_pos]
    exact ⟨1, special_one e⟩
  exact (hlt.trans_le ((stable_size hne hs).trans ha.le)).false

/-- Separability and the degree are secured by nonvanishing of the
leading coefficient and discriminant. -/
def RegularSpecializations (a : Fin k → ℝ) : Prop :=
  ∀ B D : ℕ, 1 ≤ B → 1 ≤ D → ∃ η : ℝ, 0 < η ∧ ∀ᶠ m : ℕ in atTop,
    ∀ (z : Fin k → ℤ) (K : Type) [Field K] [NumberField K] (F : Family k K),
      Admissible B D F → cost a m z F ≤ η*m →
      (specialize F z).natDegree = F.natDegree ∧ (specialize F z).Separable

/-- The monic moving root exclusion of Section 7.2. -/
def RootExclusion (a : Fin k → ℝ) : Prop :=
  ∀ B D : ℕ, 1 ≤ B → 1 ≤ D → ∃ η : ℝ, 0 < η ∧ ∀ᶠ m : ℕ in atTop,
    ∀ (z : Fin k → ℤ) (K : Type) [Field K] [NumberField K] (R : Family k K),
      Admissible B D R → R.Monic → (∀ y, ¬(generic R).IsRoot y) →
      cost a m z R ≤ η*m → ∀ y, ¬(specialize R z).IsRoot y

/-- Uniform construction of the subset resolvents. No assumptions here
involve the sequence of algebraic powers or the time variable. -/
def ResolventConstruction (k B D : ℕ) : Prop :=
  ∃ D' : ℕ, 1 ≤ D' ∧ ∃ C : ℝ, 1 ≤ C ∧
    ∀ (z : Fin k → ℤ) (K : Type) [Field K] [NumberField K] (F : Family k K),
      Admissible B D F → (specialize F z).natDegree = F.natDegree → (specialize F z).Separable →
      ∃ e : RootSpace (generic F) ≃ RootSpace (specialize F z),
        specialImage e ⊆ genericImage (generic F) ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ (genericImage (generic F)).ncard →
          ∃ R : Family k K, Admissible B D' R ∧ R.Monic ∧
            polyHeight R ≤ C * (polyHeight F + 1) ∧ Detects e j R

theorem uniform_from_resolvents {a : Fin k → ℝ} (hreg : RegularSpecializations a)
    (hroot : RootExclusion a) (hr : ∀ B D, 1 ≤ B → 1 ≤ D → ResolventConstruction k B D) :
    Uniform a := by
  intro B D hB hD
  obtain ⟨D',hD',C,hC,hres⟩ := hr B D hB hD
  obtain ⟨η,hη,hreg⟩ := hreg B D hB hD
  obtain ⟨δ,hδ,hroot⟩ := hroot B D' hB hD'
  have hc : 0 < C := by linarith
  let t := δ/2/C
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((hreg.and hroot).and (eventual_linear_bound C (half_pos hδ)))
  refine ⟨min η t, lt_min hη ht, max N 1, le_max_right _ _, ?_⟩
  intro m hm z K fld num F hf hcost
  obtain ⟨⟨hg,hn⟩, hlin⟩ := hN m ((le_max_left _ _).trans hm)
  obtain ⟨hdeg,hsep⟩ := hg z K F hf (hcost.trans (mul_le_mul_of_nonneg_right
    (min_le_left _ _) (Nat.cast_nonneg _)))
  refine ⟨hdeg,hsep,?_⟩
  by_contra hd
  obtain ⟨e,hi,hdet⟩ := hres z K F hf hdeg hsep
  obtain ⟨R,hR,hmR,hheight,hh⟩ := hdet (specialImage e).ncard
    ((Set.ncard_pos).mpr ⟨1,special_one e⟩) (Set.ncard_le_ncard hi)
  obtain ⟨hno,y,hy⟩ := resolvent_of_drop e hi hd hh
  apply hn z K R hR hmR hno _ y hy
  have hsmall := hcost.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
  have hu := mul_le_mul_of_nonneg_left hsmall hc.le
  rw [← mul_assoc, show C * t = δ/2 from mul_div_cancel₀ _ hc.ne'] at hu
  have h₁ := mul_le_mul_of_nonneg_right hC (logDisc_nonneg K)
  have h₂ := mul_le_mul_of_nonneg_right hC (logError_nonneg a m z)
  unfold cost at *
  linarith

end RPH
