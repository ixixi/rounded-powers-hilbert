module

public import RPH.Diagonal
public import RPH.CenterExclusion
public import RPH.PrimitiveGalois

@[expose] public section


/-! Original failed specializations at increasing times in any set.
The field and equation are retained throughout the extraction. -/
noncomputable section
open Filter Polynomial IntermediateField
open scoped Topology
namespace RPH
variable {k : ℕ} {a : ℕ → Fin k → ℝ} {S : Set ℕ}

def Trial.chargeAt (x : Trial k) (a : ℕ → Fin k → ℝ) :=
  costAt a x.time x.z x.F

theorem Trial.chargeAt_powers (x : Trial k) (b : Fin k → ℝ) :
    x.chargeAt (fun m i => b i ^ m) = x.charge b := rfl

/-- The degree bounds are unchanged on the two sides of the equivalence. -/
theorem not_uniformOn_at_degree_iff (B D : ℕ) :
    ¬ (∃ η : ℝ, 0 < η ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧
      ∀ m : ℕ, m₀ ≤ m → m ∈ S → ∀ (z : Fin k → ℤ) (K : Type) [Field K] [NumberField K]
        (F : Family k K), Admissible B D F → costAt a m z F ≤ η * m → Preserved F z) ↔
    ∃ x : ℕ → Trial k,
      StrictMono (fun j => (x j).time) ∧
      (∀ j, 0 < (x j).time ∧ (x j).time ∈ S ∧ (x j).good B D ∧ (x j).failed) ∧
      Sublinear (fun j => (x j).time) (fun j => logErrorAt a (x j).time (x j).z) ∧
      Sublinear (fun j => (x j).time) (fun j => polyHeight (x j).F) ∧
      Sublinear (fun j => (x j).time) (fun j => logDisc (x j).K) := by
  constructor
  · intro h
    push Not at h
    let P (j : ℕ) (x : Trial k) := x.time ∈ S ∧ x.good B D ∧ x.failed ∧
      x.chargeAt a ≤ (1 / ((j : ℝ) + 1)) * x.time
    have hP (j N : ℕ) : ∃ x : Trial k, N < x.time ∧ P j x := by
      obtain ⟨m, hm, hs, z, K, fld, num, F, hF, hc, hf⟩ :=
        h (1 / ((j : ℝ)+1)) (by positivity) (N+1) (by omega)
      exact ⟨{time := m, z := z, K := K, field := fld, number := num, F := F},
        hm, hs, hF, hf, hc⟩
    obtain ⟨x, hx, hx'⟩ := diagonal Trial.time P hP
    have h₁ (j) := logErrorAt_nonneg a (x j).time (x j).z
    have h₂ (j) := polyHeight_nonneg (x j).F
    have h₃ (j) := logDisc_nonneg (x j).K
    have hc : Sublinear (fun j => (x j).time) (fun j => (x j).chargeAt a) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat ?_ ?_
      · exact fun j => div_nonneg (add_nonneg (add_nonneg (h₁ j) (h₂ j)) (h₃ j)) (by positivity)
      · exact fun j => (div_le_iff₀ (by exact_mod_cast (hx' j).1 :
          (0 : ℝ) < (x j).time)).mpr (hx' j).2.2.2.2
    refine ⟨x,hx,fun j => ⟨(hx' j).1, (hx' j).2.1, (hx' j).2.2.1, (hx' j).2.2.2.1⟩,
      hc.mono h₁ ?_, hc.mono h₂ ?_, hc.mono h₃ ?_⟩ <;>
      intro j <;> unfold Trial.chargeAt costAt <;> linarith [h₁ j,h₂ j,h₃ j]
  · rintro ⟨x,hx,hbad,h₁,h₂,h₃⟩ ⟨η,hη,N,_,hu⟩
    have hc := (h₁.add h₂).add h₃
    obtain ⟨j,hm,hj⟩ := ((hx.tendsto_atTop.eventually (eventually_ge_atTop N)).and
      (Tendsto.eventually hc (gt_mem_nhds hη))).exists
    obtain ⟨ht,hs,hg,hf⟩ := hbad j
    exact hf (hu _ hm hs _ _ (x j).F hg
      ((div_lt_iff₀ (Nat.cast_pos.mpr ht)).mp hj).le)

theorem not_uniformOn_iff :
    ¬ UniformOn a S ↔ ∃ B D : ℕ, 1 ≤ B ∧ 1 ≤ D ∧ ∃ x : ℕ → Trial k,
      StrictMono (fun j => (x j).time) ∧
      (∀ j, 0 < (x j).time ∧ (x j).time ∈ S ∧ (x j).good B D ∧ (x j).failed) ∧
      Sublinear (fun j => (x j).time) (fun j => logErrorAt a (x j).time (x j).z) ∧
      Sublinear (fun j => (x j).time) (fun j => polyHeight (x j).F) ∧
      Sublinear (fun j => (x j).time) (fun j => logDisc (x j).K) := by
  simp only [UniformOn, not_forall, exists_prop, not_uniformOn_at_degree_iff]

theorem not_uniformAt_iff :
    ¬ UniformAt a ↔ ∃ B D : ℕ, 1 ≤ B ∧ 1 ≤ D ∧ ∃ x : ℕ → Trial k,
      StrictMono (fun j => (x j).time) ∧
      (∀ j, 0 < (x j).time ∧ (x j).good B D ∧ (x j).failed) ∧
      Sublinear (fun j => (x j).time) (fun j => logErrorAt a (x j).time (x j).z) ∧
      Sublinear (fun j => (x j).time) (fun j => polyHeight (x j).F) ∧
      Sublinear (fun j => (x j).time) (fun j => logDisc (x j).K) := by
  simp only [← uniformOn_univ, not_uniformOn_iff, Set.mem_univ, true_and]

/-- A single primitive element and equation for the entire time set. -/
theorem Primitive.specialization_on (U : UniformOn a S)
    (K : Type) [Field K] [NumberField K] (L : Type) [Field L]
    [Algebra (Functions k K) L] [FiniteDimensional (Functions k K) L]
    [IsGalois (Functions k K) L] :
    ∃ (x : L) (F : Family k K),
      (Functions k K)⟮x⟯ = ⊤ ∧ aeval x (generic F) = 0 ∧ Irreducible (generic F) ∧
      F.natDegree = Module.finrank (Functions k K) L ∧
      Primitive.Regular (L ≃ₐ[Functions k K] L) (generic F) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, m ∈ S →
        ∀ z : Fin k → ℤ, logErrorAt a m z ≤ c * m → Preserved F z ∧
          Primitive.Regular (L ≃ₐ[Functions k K] L) (specialize F z) := by
  obtain ⟨x,F,hx,ha,hF,hdeg,hreg⟩ := Primitive.equation K k L
  obtain ⟨c,hc,h⟩ := U.fixed F (by rw [hdeg]; exact Module.finrank_pos) hF.separable
  refine ⟨x,F,hx,ha,hF,hdeg,hreg,c,hc,?_⟩
  filter_upwards [h] with m hm hs z hz
  exact ⟨hm hs z hz,Primitive.transport hreg (hm hs z hz).2.2⟩

end RPH
