module

public import RPH.Avoid

@[expose] public section


/-! A sequential test for U. In all asymptotic statements the denominator is
the actual observation time, even after passage to a subsequence. -/
noncomputable section
open Filter
open scoped Topology
namespace RPH
variable {k : ℕ}

/-- One specialization, with the number field stored as part of the data. -/
structure Trial (k : ℕ) where
  time : ℕ
  z : Fin k → ℤ
  K : Type
  [field : Field K]
  [number : NumberField K]
  F : Family k K
attribute [instance] Trial.field Trial.number

def Trial.good (x : Trial k) (B D : ℕ) : Prop := Admissible B D x.F

def Trial.failed (x : Trial k) : Prop := ¬ Preserved x.F x.z

def Trial.charge (x : Trial k) (a : Fin k → ℝ) := cost a x.time x.z x.F

def Sublinear (m : ℕ → ℕ) (u : ℕ → ℝ) : Prop :=
  Tendsto (fun j => u j / (m j : ℝ)) atTop (𝓝 0)

theorem Sublinear.add {m : ℕ → ℕ} {u v : ℕ → ℝ}
    (hu : Sublinear m u) (hv : Sublinear m v) : Sublinear m (fun j => u j + v j) := by
  unfold Sublinear at *
  simpa only [add_div, zero_add] using hu.add hv

theorem Sublinear.restrict {m : ℕ → ℕ} {u : ℕ → ℝ}
    (hu : Sublinear m u) {f : ℕ → ℕ} (hf : StrictMono f) :
    Sublinear (m ∘ f) (u ∘ f) := by
  exact Tendsto.comp hu hf.tendsto_atTop

theorem Sublinear.mono {m : ℕ → ℕ} {u v : ℕ → ℝ}
    (hu : Sublinear m u) (hv : ∀ j, 0 ≤ v j) (hle : ∀ j, v j ≤ u j) :
    Sublinear m v :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun j => div_nonneg (hv j) (Nat.cast_nonneg _))
    (fun j => div_le_div_of_nonneg_right (hle j) (Nat.cast_nonneg _))

theorem diagonal {α : Type*} (t : α → ℕ) (P : ℕ → α → Prop)
    (h : ∀ j N, ∃ x, N < t x ∧ P j x) :
    ∃ f : ℕ → α, StrictMono (fun j => t (f j)) ∧
      ∀ j, 0 < t (f j) ∧ P j (f j) := by
  choose g hg using h
  let f : ℕ → α := Nat.rec (g 0 0) (fun j y => g (j+1) (t y))
  refine ⟨f, strictMono_nat_of_lt_succ fun j => (hg (j+1) (t (f j))).1, ?_⟩
  rintro (_ | j)
  · exact hg 0 0
  · exact ⟨lt_of_le_of_lt (Nat.zero_le _) (hg (j+1) (t (f j))).1, (hg (j+1) (t (f j))).2⟩

theorem not_uniform_iff {a : Fin k → ℝ} :
    ¬ Uniform a ↔ ∃ B D : ℕ, 1 ≤ B ∧ 1 ≤ D ∧ ∃ x : ℕ → Trial k,
      StrictMono (fun j => (x j).time) ∧
      (∀ j, (x j).good B D ∧ (x j).failed) ∧
      Sublinear (fun j => (x j).time) (fun j => logError a (x j).time (x j).z) ∧
      Sublinear (fun j => (x j).time) (fun j => polyHeight (x j).F) ∧
      Sublinear (fun j => (x j).time) (fun j => logDisc (x j).K) := by
  constructor
  · intro h
    unfold Uniform at h
    push Not at h
    obtain ⟨B,D,hB,hD,h⟩ := h
    let P (j : ℕ) (x : Trial k) := x.good B D ∧ x.failed ∧
      x.charge a ≤ (1 / ((j : ℝ) + 1)) * x.time
    have hP (j N : ℕ) : ∃ x : Trial k, N < x.time ∧ P j x := by
      obtain ⟨m, hm, z, K, fld, num, F, hF, hc, hf⟩ :=
        h (1 / ((j : ℝ)+1)) (by positivity) (N+1) (by omega)
      exact ⟨{time := m, z := z, K := K, field := fld, number := num, F := F}, hm, hF, hf, hc⟩
    obtain ⟨x, hx, hx'⟩ := diagonal Trial.time P hP
    have h₁ (j) := logError_nonneg a (x j).time (x j).z
    have h₂ (j) := polyHeight_nonneg (x j).F
    have h₃ (j) := logDisc_nonneg (x j).K
    have hc : Sublinear (fun j => (x j).time) (fun j => (x j).charge a) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat ?_ ?_
      · exact fun j => div_nonneg (add_nonneg (add_nonneg (h₁ j) (h₂ j)) (h₃ j)) (by positivity)
      · exact fun j => (div_le_iff₀ (by exact_mod_cast (hx' j).1 :
          (0 : ℝ) < (x j).time)).mpr (hx' j).2.2.2
    refine ⟨B,D,hB,hD,x,hx,fun j => ⟨(hx' j).2.1, (hx' j).2.2.1⟩,
      hc.mono h₁ ?_, hc.mono h₂ ?_, hc.mono h₃ ?_⟩ <;>
      intro j <;> unfold Trial.charge cost <;> linarith [h₁ j,h₂ j,h₃ j]
  · rintro ⟨B,D,hB,hD,x,hx,hbad,h₁,h₂,h₃⟩ h
    obtain ⟨η,hη,N,hN,hu⟩ := h B D hB hD
    have hc := (h₁.add h₂).add h₃
    obtain ⟨j,hm,hj⟩ := ((hx.tendsto_atTop.eventually (eventually_ge_atTop N)).and
      (Tendsto.eventually hc (gt_mem_nhds hη))).exists
    have ht : (0 : ℝ) < (x j).time := by exact_mod_cast hN.trans hm
    exact (hbad j).2 (hu _ hm _ _ (x j).F (hbad j).1 ((div_lt_iff₀ ht).mp hj).le)

end RPH
