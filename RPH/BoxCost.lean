module

public import RPH.BoxObservation

@[expose] public section


/-! Outside costs pass from the field generators to every member of the
untranslated monomial basis. Local costs are measured before fixing the width. -/
noncomputable section
open NumberField Filter Module Height RPH.Moving RPH.Parameters RPH.GenericGerms
open RPH.GenericIndependence RPH.GenericBounds
open scoped Classical Topology
namespace RPH.Box
variable {K Ω I : Type} [Field K] [NumberField K] [Field Ω]
  {m : ℕ → ℕ} {S : Finset (FinitePlace K)}

theorem sublinear_squeeze {u v : ℕ → ℝ} (hv : Sublinear m v)
    (h : ∀ᶠ n in atTop, 0 ≤ u n ∧ u n ≤ v n) : Sublinear m u :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
    (h.mono fun _ he => div_nonneg he.1 (Nat.cast_nonneg _))
    (h.mono fun _ he => div_le_div_of_nonneg_right he.2 (Nat.cast_nonneg _))

theorem fee_family [Fintype I] [Nonempty I] {x : I → ℕ → K}
    (hx : ∀ i, ∀ᶠ n in atTop, x i n ≠ 0)
    (h : ∀ i, Sublinear m (fun n => fee S (x i n))) :
    Sublinear m (fun n => outsidePlus S (fun i => x i n)) := by
  have he : Sublinear m (fun n => ∑ i, fee S (x i n)) := by
    unfold Sublinear at *
    simpa [Finset.sum_div] using tendsto_finsetSum Finset.univ (fun i _ => h i)
  exact sublinear_squeeze he ((eventually_all.mpr hx).mono fun _ hh => fees S hh)

def Low (S : Finset (FinitePlace K)) (m : ℕ → ℕ) (x : Sequences K) : Prop :=
  ∀ y, emit K y = x → Sublinear m (fun n => fee S (y n))

theorem low_of (y : ℕ → K) (h : Sublinear m (fun n => fee S (y n))) :
    Low S m (emit K y) := by
  intro z hz
  refine Tendsto.congr' ?_ h
  filter_upwards [emit_eq.mp hz] with n hn
  simp [hn]

theorem low_mul {x z : Sequences K} (hx : IsUnit x) (hz : IsUnit z)
    (h : Low S m x) (h' : Low S m z) : Low S m (x*z) := by
  obtain ⟨G,hG⟩ := lift_exists K
  have hx' := unit_nonzero (x := G x) (by rw [hG]; exact hx)
  have hz' := unit_nonzero (x := G z) (by rw [hG]; exact hz)
  intro y hy
  have he : y =ᶠ[atTop] G x * G z := emit_eq.mp (by rw [hy,map_mul,hG,hG])
  apply sublinear_squeeze ((h (G x) (hG x)).add (h' (G z) (hG z)))
  filter_upwards [hx',hz',he] with n h₁ h₂ hh
  rw [hh,Pi.mul_apply]
  exact mul_fee S h₁ h₂

theorem low_pow {x : Sequences K} (hx : IsUnit x) (h : Low S m x) (n : ℕ) :
    Low S m (x^n) := by
  induction n with
  | zero =>
    rw [pow_zero,← map_one (emit K)]
    apply low_of
    have hz : fee S 1 = 0 := by
      rw [singleton_outside (Finset.Subset.refl S) (fun v _ => map_one v.val)]
      simp
    simp [Sublinear,hz]
  | succ n ih =>
    rw [pow_succ]
    exact low_mul (hx.pow n) hx ih h

def Growth (m : ℕ → ℕ) (x : Sequences K) : Prop :=
  ∀ y, emit K y = x → linearGrowth m (fun n => logHeight₁ (y n))

def upper (m : ℕ → ℕ) (S : Finset (FinitePlace K))
    (G : Sequences K →ₗ[K] (ℕ → K)) (x : I → Sequences K)
    [Fintype I] [Nonempty I] (v : Moving.Place S) (n : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => max 0 (localLog v (G (x i) n) / (m n : ℝ))

theorem upper_spec [Fintype I] [Nonempty I] (x : I → Sequences K)
    (hx : ∀ i, IsUnit (x i)) (h : ∀ i, Growth m (x i))
    (G : Sequences K →ₗ[K] (ℕ → K)) (hG : ∀ y, emit K (G y) = y)
    (v : Moving.Place S) (i : I) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, localLog v (G (x i) n) / (m n:ℝ) ≤
      limsup (upper m S G x v) atTop + ε := by
  choose C hC hh using fun j => h j _ (hG _)
  obtain ⟨D,hD⟩ := Finite.exists_le C
  let d : ℝ := Module.finrank ℚ K
  have hd : 0 < d := by unfold d;exact_mod_cast Module.finrank_pos
  have hu : IsBoundedUnder (· ≤ ·) atTop (upper m S G x v) := by
    refine ⟨max 0 (D/d),?_⟩
    change ∀ᶠ n in atTop, upper m S G x v n ≤ _
    have hn (j : I) : ∀ᶠ n in atTop, G (x j) n ≠ 0 :=
      unit_nonzero (by rw [hG];exact hx _)
    filter_upwards [eventually_all.mpr hn,eventually_all.mpr hh] with n hn hh
    apply Finset.sup'_le
    intro j _
    apply max_le_max le_rfl
    have e := div_le_div_of_nonneg_right
      ((le_abs_self _).trans (abs_local_le v (hn j))) (Nat.cast_nonneg (α := ℝ) (m n))
    rw [div_right_comm _ _ (m n : ℝ)] at e
    exact e.trans (div_le_div_of_nonneg_right ((hh j).trans (hD j)) hd.le)
  filter_upwards [eventually_lt_of_limsup_lt (f := atTop) (u := upper m S G x v)
    (lt_add_of_pos_right _ hε) hu] with n hn
  exact (le_max_right (0:ℝ) _).trans ((Finset.le_sup' (f := fun j =>
    max 0 (localLog v (G (x j) n) / (m n:ℝ))) (Finset.mem_univ i)).trans hn.le)

end RPH.Box
