module

public import RPH.CoefficientLift

@[expose] public section


/-! The entire geometric images over any algebraically closed field. -/
noncomputable section
open scoped Classical
open RPH.FreeClosure
namespace RPH.Coefficient
variable {s N : ℕ} {K : Type} [Field K]

def Target (v : Fin s → K) : Prop :=
  ∀ i, i.val+1 = s → v i ≠ 0

theorem target_iff (x : Fin s → K) : Target (first s x) ↔ ∀ i, x i ≠ 0 := by
  have ht := last x
  rw [Fintype.card_fin] at ht
  constructor
  · intro h i
    let j : Fin s := ⟨s-1,by have := i.isLt; omega⟩
    have he : j.val+1 = s := by unfold j; have := i.isLt; simp; omega
    have hn := h j he
    rw [first,he,ht] at hn
    exact Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ i)
  · intro h j hj
    rw [first,hj,ht]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => h i

variable [IsAlgClosed K]

theorem free_image (hn : 0 < N) (v : Fin s → K) :
    (∃ y : Fin s → Kˣ, first s (powered N y) = v) ↔ Target v := by
  constructor
  · rintro ⟨y,rfl⟩
    exact (target_iff _).mpr fun i => (y i ^ N).ne_zero
  · intro hv
    obtain ⟨x,rfl⟩ := split (Fintype.card_fin s) v
    obtain ⟨y,hy⟩ := lift_order hn x ((target_iff _).mp hv)
    exact ⟨y,by rw [hy]⟩

theorem prescribed (v : Fin s → K) (c : K) :
    ∃ x : Index s → K, first s x = v ∧ (∏ i, x i) = c := by
  let w : Fin (s+1) → K := Fin.snoc v c
  obtain ⟨x,hx⟩ := split (show Fintype.card (Index s) = s+1 by simp [Index]) w
  refine ⟨x,funext fun j => ?_,?_⟩
  · exact (congrFun hx j.castSucc).trans (Fin.snoc_castSucc _ _ _)
  · have ht := last x
    rw [show Fintype.card (Index s) = s+1 by simp [Index]] at ht
    exact ht.symm.trans ((congrFun hx (Fin.last s)).trans (Fin.snoc_last _ _))

theorem product_lifts (hn : 0 < N) (ρ : Kˣ) (v : Fin s → K) :
    ∃ y : Fin s → Kˣ, (∏ i, complete ρ y i) = ρ ∧
      first s (powered N (complete ρ y)) = v := by
  obtain ⟨x,hx,hp⟩ := prescribed v (↑(ρ ^ N) : K)
  obtain ⟨y,hy,he⟩ := lift_fixed hn ρ x hp
  exact ⟨y,hy,by rw [he,hx]⟩

theorem product_image (s : ℕ) (hn : 0 < N) (c : Kˣ) :
    Function.Surjective (fun y : Fin s → Kˣ => first s (fixed N c y)) := by
  intro v
  obtain ⟨ρ,hρ⟩ := lift hn (c : K) c.ne_zero
  obtain ⟨y,-,he⟩ := product_lifts hn ρ v
  exact ⟨y,by dsimp only; rw [← show ρ ^ N = c from Units.ext hρ,fixed_eq];exact he⟩

theorem pair_image (s : ℕ) (hn : 0 < N) :
    Function.Surjective (fun y : Fin s → Kˣ => first s (side N ∘ y)) := by
  intro v
  obtain ⟨x,hx⟩ := split (Fintype.card_fin s) v
  obtain ⟨y,hy⟩ := lift_pairs hn x
  exact ⟨y,by dsimp only; rw [hy,hx]⟩

end RPH.Coefficient
