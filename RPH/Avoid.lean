module

public import RPH.Basic

@[expose] public section


/-! Consequences of the moving statement for all fixed polynomial thin sets. -/
noncomputable section
open Polynomial Filter
namespace RPH
variable {k : ℕ} {K L : Type} [Field K] [Field L]

theorem SameAction.no_root {P : Polynomial K} {Q : Polynomial L}
    (h : SameAction P Q) (hi : Irreducible P) (hs : P.Separable)
    (hd : 2 ≤ P.natDegree) (hne : Q ≠ 0) (y : L) : ¬Q.IsRoot y := by
  classical
  intro hy
  let : Fact ((P.map (algebraMap K (AlgebraicClosure K))).Splits) :=
    ⟨IsAlgClosed.splits _⟩
  have hy' : algebraMap L (AlgebraicClosure L) y ∈ Q.rootSet (AlgebraicClosure L) := by
    refine mem_rootSet.mpr ⟨hne, ?_⟩
    rw [aeval_def, eval₂_at_apply, show eval y Q = 0 from hy, map_zero]
  let b : RootSpace Q := ⟨_, hy'⟩
  obtain ⟨e, he, _⟩ := h
  let x := e.symm b
  have hx : e x = b := e.apply_symm_apply _
  have hall (x' : RootSpace P) : x' = x := by
    obtain ⟨g, hg⟩ :=
      (Gal.galAction_isPretransitive P (AlgebraicClosure K) hi).exists_smul_eq x x'
    obtain ⟨σ, rfl⟩ := Gal.restrict_surjective P (AlgebraicClosure K) g
    obtain ⟨τ, hτ⟩ := he σ
    have hσ : (⟨σ x.val, rootSet_mapsTo σ.toAlgHom x.property⟩ : RootSpace P) = x' :=
      (Subtype.ext (Gal.restrict_smul σ x).symm).trans hg
    apply e.injective
    apply Subtype.ext
    rw [← hσ, hτ x, hx]
    exact τ.commutes _
  have hc : Fintype.card (P.rootSet (AlgebraicClosure K)) ≤ 1 :=
    Fintype.card_le_one_iff.mpr fun u v => (hall u).trans (hall v).symm
  rw [card_rootSet_eq_natDegree hs (IsAlgClosed.splits _)] at hc
  omega

theorem natDegree_le_totalDegree (F : Family k K) : F.natDegree ≤ totalDegree F := by
  by_cases h : F = 0
  · simp [h]
  · exact le_trans (Nat.le_add_right _ _) (Finset.le_sup
      (f := fun n => n + (F.coeff n).totalDegree) (natDegree_mem_support_of_nonzero h))

theorem Preserved.no_root {F : Family k K} {z : Fin k → ℤ} [CharZero K]
    (h : Preserved F z) (hi : Irreducible (generic F)) (hd : 2 ≤ F.natDegree)
    (y : K) : ¬(specialize F z).IsRoot y := by
  apply h.2.2.no_root hi hi.separable (by rwa [generic_degree])
  intro hz
  have := h.1
  rw [hz, natDegree_zero] at this
  omega

theorem eventual_linear_bound (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, C ≤ η * m := by
  obtain ⟨N, hN⟩ := exists_nat_gt (C / η)
  filter_upwards [eventually_ge_atTop N] with m hm
  rw [mul_comm, ← div_le_iff₀ hη]
  exact hN.le.trans (by exact_mod_cast hm)

theorem Uniform.budget {a : Fin k → ℝ} (h : Uniform a)
    (K : Type) [Field K] [NumberField K] (D : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ m : ℕ in atTop,
    ∀ (z : Fin k → ℤ) (F : Family k K), 1 ≤ F.natDegree → totalDegree F ≤ D →
      (generic F).Separable → logError a m z + polyHeight F ≤ η * m → Preserved F z := by
  obtain ⟨η, hη, N, _, hN⟩ :=
    h (Module.finrank ℚ K + 1) (D+1) (by omega) (by omega)
  refine ⟨η/2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventual_linear_bound (logDisc K)
    (half_pos hη)] with m hm hC
  intro z F hd hD hs hc
  exact hN m hm z K F ⟨by omega, hd, natDegree_le_totalDegree F, by omega, hs⟩
    (by unfold cost; linarith)

theorem Uniform.no_root_budget {a : Fin k → ℝ} (h : Uniform a)
    (K : Type) [Field K] [NumberField K] (D : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ m : ℕ in atTop,
    ∀ (z : Fin k → ℤ) (F : Family k K), 2 ≤ F.natDegree → totalDegree F ≤ D →
      Irreducible (generic F) → logError a m z + polyHeight F ≤ η * m →
      ∀ y : K, ¬ (specialize F z).IsRoot y := by
  obtain ⟨η, hη, hN⟩ := h.budget K D
  refine ⟨η, hη, ?_⟩
  filter_upwards [hN] with m hm
  intro z F hd hD hi hc
  exact (hm z F (by omega) hD hi.separable hc).no_root hi hd

/-- Polynomial description, restricted to integer inputs. Relating arbitrary
generically finite covers to this presentation is a separate geometric step. -/
inductive PolyThin (K : Type) [Field K] : Set (Fin k → ℤ) → Prop
  | closed (A : Params k K) (ha : A ≠ 0) :
    PolyThin K {z | MvPolynomial.eval (fun i => (z i : K)) A = 0}
  | cover (F : Family k K) (hi : Irreducible (generic F)) (hd : 2 ≤ F.natDegree) :
    PolyThin K {z | ∃ y : K, (specialize F z).IsRoot y}
  | union {s t} (hs : PolyThin K s) (ht : PolyThin K t) : PolyThin K (s ∪ t)
  | subset {s t} (ht : PolyThin K t) (h : s ⊆ t) : PolyThin K s

def PolyUH (K : Type) [Field K] (z : ℕ → Fin k → ℤ) : Prop :=
  ∀ T, PolyThin K T → {m | z m ∈ T}.Finite

theorem Uniform.fixed {a : Fin k → ℝ} (h : Uniform a)
    [NumberField K] (F : Family k K) (hd : 1 ≤ F.natDegree) (hs : (generic F).Separable) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
      ∀ z : Fin k → ℤ, logError a m z ≤ c * m → Preserved F z := by
  obtain ⟨η, hη, hN⟩ := h.budget K (totalDegree F)
  refine ⟨η/2, by positivity, ?_⟩
  filter_upwards [hN, eventual_linear_bound (polyHeight F) (half_pos hη)] with m hm hc
  exact fun z hz => hm z F hd le_rfl hs (by linarith)

theorem Uniform.exclusion {a : Fin k → ℝ} (h : Uniform a)
    [NumberField K] {T : Set (Fin k → ℤ)} (ht : PolyThin K T) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
      ∀ z : Fin k → ℤ, logError a m z ≤ c * m → z ∉ T := by
  induction ht with
  | closed A ha =>
    let F : Family k K := C A * X
    have hd : F.natDegree = 1 := natDegree_C_mul_X A ha
    have hi : Irreducible (generic F) := by
      apply irreducible_of_degree_eq_one
      rw [degree_eq_natDegree (by intro he; have := generic_degree F
                                  rw [he, natDegree_zero, hd] at this; omega),
        generic_degree, hd]
      simp
    obtain ⟨c, hc, hN⟩ := h.fixed F hd.ge hi.separable
    refine ⟨c, hc, ?_⟩
    filter_upwards [hN] with m hm
    intro z hz hzero
    change MvPolynomial.eval (fun i => (z i : K)) A = 0 at hzero
    have hdeg := (hm z hz).1
    rw [hd] at hdeg
    simp [specialize, F, hzero] at hdeg
  | cover F hi hd =>
    obtain ⟨c, hc, hN⟩ := h.fixed F (by omega) hi.separable
    refine ⟨c, hc, ?_⟩
    filter_upwards [hN] with m hm
    rintro z hz ⟨y, hy⟩
    exact (hm z hz).no_root hi hd y hy
  | union _ _ hs ht =>
    obtain ⟨c, hc, h₁⟩ := hs
    obtain ⟨d, hd, h₂⟩ := ht
    refine ⟨min c d, lt_min hc hd, ?_⟩
    filter_upwards [h₁, h₂] with m h₁m h₂m
    intro z hz
    exact not_or.mpr ⟨h₁m z (hz.trans (mul_le_mul_of_nonneg_right
      (min_le_left _ _) (by positivity))), h₂m z (hz.trans (mul_le_mul_of_nonneg_right
      (min_le_right _ _) (by positivity)))⟩
  | subset _ hsub ih =>
    obtain ⟨c, hc, hN⟩ := ih
    refine ⟨c, hc, ?_⟩
    filter_upwards [hN] with m hm
    exact fun z hz hmem => hm z hz (hsub hmem)

theorem Uniform.avoid {a : Fin k → ℝ} (h : Uniform a)
    (K : Type) [Field K] [NumberField K] {z : ℕ → Fin k → ℤ}
    (hz : BoundedRounding a z) : PolyUH K z := by
  intro T ht
  obtain ⟨c, hc, hN⟩ := h.exclusion ht
  obtain ⟨C, hC⟩ := hz.logError_le
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hN.and (eventual_linear_bound C hc))
  exact (Set.finite_Iio N).subset (fun m hm =>
    lt_of_not_ge fun hge => (hN m hge).1 _ ((hC m).trans (hN m hge).2) hm)

end RPH
