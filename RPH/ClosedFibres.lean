module

public import RPH.Dominance
public import RPH.LatticeCases

@[expose] public section


/-! Relative algebraic closedness for the three standard coefficient
families is the only geometric input left in the rank calculation. -/
noncomputable section
open scoped Classical
open IntermediateField
namespace RPH.ClosedFibres
open StandardSums Coordinate Newton Dominance LatticeCases

variable {s d N k : ℕ}

def Closed (y : Fin d → F s) : Prop :=
  let T := adjoin ℂ (Set.range y)
  ∀ z : F s, IsAlgebraic T z → z ∈ T

def FreeCase (s d N : ℕ) : Prop := Closed (first d (E (free s N)))

def FixedProductCase (s d N : ℕ) : Prop :=
  ∀ C : ℂ, C ≠ 0 → Closed (first d (E (product s N C)))

def ReciprocalCase (s d N : ℕ) : Prop := Closed (first d (E (Reciprocal.sides (free s N))))

theorem free_iff (hd : d ≤ s) (hn : 0 < N) : FreeTest s d N ↔ FreeCase s d N :=
  ⟨fun h => h.2,fun h => ⟨dom_free hn hd,h⟩⟩

theorem product_iff (hd : d ≤ s) (hn : 0 < N) : ProductTest s d N ↔ FixedProductCase s d N :=
  ⟨fun h C hc => (h C hc).2,fun h C hc => ⟨dom_product hn hd C,h C hc⟩⟩

theorem reciprocal_iff (hd : d ≤ s) (hn : 0 < N) : PairTest s d N ↔ ReciprocalCase s d N :=
  ⟨fun h => h.2,fun h => ⟨dom_pair hn hd,h⟩⟩

theorem empty (s N : ℕ) : FreeTest s 0 N ∧ ProductTest s 0 N ∧ PairTest s 0 N :=
  ⟨regularMap_empty _,fun _ _ => regularMap_empty _,regularMap_empty _⟩

def Remaining : Prop := ∀ s d N : ℕ, 0 < d → d < s → 0 < N →
  FreeCase s d N ∧ FixedProductCase s d N ∧ ReciprocalCase s d N

theorem remaining_iff : Remaining ↔ Tests := by
  unfold Remaining Tests
  refine forall_congr' (fun s => forall_congr' (fun d => forall_congr' (fun N =>
    forall_congr' (fun _ => forall_congr' (fun hd => forall_congr' (fun hn => ?_))))))
  rw [free_iff hd.le hn,product_iff hd.le hn,reciprocal_iff hd.le hn]

theorem threshold (R : Remaining) {X : ℝ} (hX : 1 < X) (ha : IsAlgebraic ℚ X) (hk : 0 < k) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (f : Frame (consecutive X k) L)
      (x : L), f.incl x = X ∧
      (0 < Rank.collapse f.incl x → 2 * Rank.collapse f.incl x ∣ f.M) ∧
      ((f.Good → IrreducibleRoots (consecutive X k)) →
        ∀ z, BoundedRounding (consecutive X k) z →
          (BelowThreshold f.incl x k ↔ PolyUH ℚ z) ∧
          (PolyUH ℚ z ↔ Uniform (consecutive X k)) ∧
          (Uniform (consecutive X k) → AllPolyUH z)) :=
  LatticeCases.threshold (remaining_iff.mp R) hX ha hk

end RPH.ClosedFibres
