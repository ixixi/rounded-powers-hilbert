module

public import RPH.Basic

@[expose] public section


/-! Error budgets for arbitrary sequences of real centres. -/
noncomputable section
namespace RPH
variable {k : ℕ}

def floorSeqAt (a : ℕ → Fin k → ℝ) (m : ℕ) (i : Fin k) : ℤ := ⌊a m i⌋

def BoundedRoundingAt (a : ℕ → Fin k → ℝ) (z : ℕ → Fin k → ℤ) : Prop :=
  ∃ C : ℝ, ∀ m i, |(z m i : ℝ) - a m i| ≤ C

theorem boundedRoundingAt_floor (a : ℕ → Fin k → ℝ) : BoundedRoundingAt a (floorSeqAt a) := by
  refine ⟨1, fun m i => ?_⟩
  rw [floorSeqAt, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  exact le_of_lt (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _))

/-- A dummy entry 1 handles a zero-dimensional tuple as well. -/
def errorSizeAt (a : ℕ → Fin k → ℝ) (m : ℕ) (z : Fin k → ℤ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun j : Option (Fin k) => j.elim 1 (fun i => |(z i : ℝ) - a m i|))

def logErrorAt (a : ℕ → Fin k → ℝ) (m : ℕ) (z : Fin k → ℤ) : ℝ :=
  Real.log (errorSizeAt a m z)

theorem one_le_errorSizeAt (a : ℕ → Fin k → ℝ) (m : ℕ) (z : Fin k → ℤ) :
    1 ≤ errorSizeAt a m z :=
  Finset.le_sup' (fun j : Option (Fin k) => j.elim 1 (fun i => |(z i : ℝ) - a m i|))
    (Finset.mem_univ none)

theorem abs_le_errorSizeAt (a : ℕ → Fin k → ℝ) (m : ℕ) (z : Fin k → ℤ) (i : Fin k) :
    |(z i : ℝ) - a m i| ≤ errorSizeAt a m z :=
  Finset.le_sup' (fun j : Option (Fin k) => j.elim 1 (fun t => |(z t : ℝ) - a m t|))
    (Finset.mem_univ (some i))

theorem logErrorAt_nonneg (a : ℕ → Fin k → ℝ) (m : ℕ) (z : Fin k → ℤ) :
    0 ≤ logErrorAt a m z := Real.log_nonneg (one_le_errorSizeAt _ _ _)

theorem BoundedRoundingAt.logErrorAt_le {a : ℕ → Fin k → ℝ} {z : ℕ → Fin k → ℤ}
    (hz : BoundedRoundingAt a z) : ∃ C : ℝ, ∀ m, logErrorAt a m (z m) ≤ C := by
  obtain ⟨c, hc⟩ := hz
  refine ⟨Real.log (max 1 c), fun m => Real.log_le_log
    (lt_of_lt_of_le zero_lt_one (one_le_errorSizeAt _ _ _)) ?_⟩
  apply Finset.sup'_le
  rintro (_ | i) _
  · exact le_max_left _ _
  · exact le_trans (hc m i) (le_max_right _ _)

variable {K : Type} [Field K]

def costAt [NumberField K] (a : ℕ → Fin k → ℝ) (m : ℕ) (z : Fin k → ℤ) (F : Family k K) : ℝ :=
  logErrorAt a m z + polyHeight F + logDisc K

def UniformAt (a : ℕ → Fin k → ℝ) : Prop :=
  ∀ B D : ℕ, 1 ≤ B → 1 ≤ D → ∃ η : ℝ, 0 < η ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧
    ∀ m : ℕ, m₀ ≤ m → ∀ (z : Fin k → ℤ) (K : Type) [Field K] [NumberField K]
      (F : Family k K), Admissible B D F → costAt a m z F ≤ η * m → Preserved F z

theorem logErrorAt_floor {k : ℕ} (a : ℕ → Fin k → ℝ) (m : ℕ) :
    logErrorAt a m (floorSeqAt a m) = 0 := by
  suffices h : errorSizeAt a m (floorSeqAt a m) = 1 by rw [logErrorAt, h, Real.log_one]
  refine le_antisymm ?_ (one_le_errorSizeAt _ _ _)
  apply Finset.sup'_le
  rintro (_ | i) _
  · exact le_rfl
  · change |(⌊a m i⌋ : ℝ) - a m i| ≤ 1
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    exact le_of_lt (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _))

def UniformOn (a : ℕ → Fin k → ℝ) (S : Set ℕ) : Prop :=
  ∀ B D : ℕ, 1 ≤ B → 1 ≤ D → ∃ η : ℝ, 0 < η ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧
    ∀ m : ℕ, m₀ ≤ m → m ∈ S → ∀ (z : Fin k → ℤ) (K : Type) [Field K] [NumberField K]
      (F : Family k K), Admissible B D F → costAt a m z F ≤ η * m → Preserved F z

def BoundedDiff (a b : ℕ → Fin k → ℝ) : Prop :=
  ∃ C : ℝ, ∀ m i, |a m i - b m i| ≤ C

theorem boundedRoundingAt_powers (a : Fin k → ℝ) (z : ℕ → Fin k → ℤ) :
    BoundedRoundingAt (fun m i => a i ^ m) z ↔ BoundedRounding a z := Iff.rfl

theorem uniformAt_powers (a : Fin k → ℝ) :
    UniformAt (fun m i => a i ^ m) ↔ Uniform a := Iff.rfl

end RPH
