module

public import RPH.CenterDiagonal
public import RPH.RootSpecialization
public import RPH.ResultantEstimate

@[expose] public section


/-! Choose one leading coefficient position on a subsequence, while
keeping the original failed equations and all three sublinear bounds. -/
noncomputable section
open Filter Polynomial Height
open scoped Classical
namespace RPH
open Bounds
variable {k : ℕ} {a : ℕ → Fin k → ℝ} {S : Set ℕ}

/-- The position records both the degree in H and the coefficient of
the leading term used to scale the equation. -/
def Trial.position (x : Trial k) : Index k :=
  (x.F.natDegree, pivotPosition x.F.leadingCoeff.support)

theorem Trial.normalized_position (x : Trial k) (h : x.F ≠ 0) :
    coordinates x.F x.position ≠ 0 ∧ coordinates (normalized x.F) x.position = 1 := by
  refine ⟨pivot_ne h,?_⟩
  change ((normalized x.F).coeff x.F.natDegree).coeff _ = 1
  rw [normalized, coeff_smul, MvPolynomial.coeff_smul, smul_eq_mul]
  exact inv_mul_cancel₀ (pivot_ne h)

/-- Even the coefficient whose height is measured may vary with the trial.
Divide by the field degree for the absolute logarithmic height. -/
theorem Trial.sublinear_coeff {x : ℕ → Trial k} (hn : ∀ j, (x j).F ≠ 0)
    (hh : Sublinear (fun j => (x j).time) (fun j => polyHeight (x j).F))
    (t : ℕ → Index k) :
    Sublinear (fun j => (x j).time) (fun j =>
      logHeight₁ (coordinates (normalized (x j).F) (t j)) / Module.finrank ℚ (x j).K) := by
  refine hh.mono (fun _ => by positivity) (fun j => ?_)
  exact div_le_div_of_nonneg_right (normalized_bound (hn j) (t j).1 (t j).2) (by positivity)

/-- Fix all three degrees and the pivot along a single subsequence.
The failure still refers to F itself, prior to normalization. -/
theorem not_uniformOn_normalized (h : ¬ UniformOn a S) :
    ∃ B D : ℕ, 1 ≤ B ∧ 1 ≤ D ∧ ∃ b d : ℕ, ∃ i : Index k, ∃ x : ℕ → Trial k,
      StrictMono (fun j => (x j).time) ∧
      (∀ j, 0 < (x j).time ∧ (x j).time ∈ S ∧ (x j).good B D ∧ (x j).failed) ∧
      Sublinear (fun j => (x j).time) (fun j => logErrorAt a (x j).time (x j).z) ∧
      Sublinear (fun j => (x j).time) (fun j => polyHeight (x j).F) ∧
      Sublinear (fun j => (x j).time) (fun j => logDisc (x j).K) ∧
      (∀ j, Module.finrank ℚ (x j).K = b ∧ totalDegree (x j).F = d ∧
        (x j).F.natDegree = i.1 ∧ coordinates (x j).F i ≠ 0 ∧
        coordinates (normalized (x j).F) i = 1 ∧
        polyHeight (normalized (x j).F) = polyHeight (x j).F ∧
        totalDegree (normalized (x j).F) = d ∧ (normalized (x j).F).natDegree = i.1) ∧
      ∀ t : ℕ → Index k, Sublinear (fun j => (x j).time) (fun j =>
        logHeight₁ (coordinates (normalized (x j).F) (t j)) / Module.finrank ℚ (x j).K) := by
  obtain ⟨B,D,hB,hD,x,hx,hbad,h₁,h₂,h₃⟩ := not_uniformOn_iff.mp h
  have hg (j) : Admissible B D (x j).F := (hbad j).2.2.1
  have hn (j) : (x j).F ≠ 0 := ne_zero_of_natDegree_gt (hg j).2.1
  let u (j : ℕ) : Fin (B+1) × Fin (D+1) × ↥(Series.terms k D) :=
    (⟨_,Nat.lt_succ_of_le (hg j).1⟩, ⟨_,Nat.lt_succ_of_le (hg j).2.2.2.1⟩,
      ⟨(x j).position,Series.position (hg j).2.2.2.1 ((x j).normalized_position (hn j)).1⟩)
  have hf : ∃ c, ∃ᶠ j in atTop, u j = c := by
    by_contra! h'
    obtain ⟨j,hj⟩ := (eventually_all.mpr h').exists
    exact hj (u j) rfl
  obtain ⟨c,hc⟩ := hf
  obtain ⟨r,hr,he⟩ := extraction_of_frequently_atTop hc
  refine ⟨B,D,hB,hD,c.1.val,c.2.1.val,c.2.2.val,x ∘ r,hx.comp hr,fun j => hbad (r j),
    h₁.restrict hr,h₂.restrict hr,h₃.restrict hr,?_,
    Trial.sublinear_coeff (fun j => hn (r j)) (h₂.restrict hr)⟩
  intro j
  rw [← he j]
  obtain ⟨hne,hone⟩ := (x (r j)).normalized_position (hn (r j))
  exact ⟨rfl,rfl,rfl,hne,hone,polyHeight_normalized (hn (r j)),
    normalized_degree (hn (r j)),normalized_nat (hn (r j))⟩

end RPH
