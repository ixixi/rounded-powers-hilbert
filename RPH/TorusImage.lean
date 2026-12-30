module

public import RPH.ProjectionImage
public import Mathlib.RingTheory.Localization.AsSubring
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

@[expose] public section


/-! Evaluate a Laurent tuple without any restriction on the torus point.
The localized ring consists of rational functions admitting a denominator
that is nonzero at every rational torus point. -/

noncomputable section
open scoped Classical nonZeroDivisors
open MvPolynomial Multiplicative
namespace RPH.Image
variable {k d s : ℕ} {K L : Type} [Field K] [Field L]

def denom (s : ℕ) (K : Type) [Field K] : Submonoid (Params s K) where
  carrier := {p | ∀ t : Fin s → Kˣ, eval (fun j => (t j : K)) p ≠ 0}
  one_mem' _ := by rw [map_one]; exact one_ne_zero
  mul_mem' h g t := by rw [map_mul]; exact mul_ne_zero (h t) (g t)

theorem denom_le (s : ℕ) (K : Type) [Field K] : denom s K ≤ (Params s K)⁰ := by
  intro p hp
  exact mem_nonZeroDivisors_of_ne_zero fun he => hp (fun _ => 1) (by rw [he, map_zero])

abbrev functionsAtTorus (s : ℕ) (K : Type) [Field K] :=
  Localization.subalgebra (Functions s K) (denom s K) (denom_le s K)

def torusEval (t : Fin s → Kˣ) : functionsAtTorus s K →+* K :=
  IsLocalization.lift (M := denom s K) (g := eval (fun j => (t j : K)))
    fun p => isUnit_iff_ne_zero.mpr (p.property t)

theorem torusEval_map (t : Fin s → Kˣ) (P : Params s K) :
    torusEval t (algebraMap _ (functionsAtTorus s K) P) = eval (fun j => (t j : K)) P :=
  IsLocalization.lift_eq _ _

def coord (j : Fin s) : (functionsAtTorus s K)ˣ :=
  (IsLocalization.map_units (functionsAtTorus s K)
    (⟨X j, fun t => by rw [eval_X]; exact (t j).ne_zero⟩ : denom s K)).unit

def laurent (S : Finset (Fin s → ℤ)) (a : (Fin s → ℤ) → K) (N : ℕ) :
    functionsAtTorus s K :=
  ∑ u ∈ S, algebraMap (Params s K) (functionsAtTorus s K) (C (a u)) *
    ∏ j, ↑(((coord j : (functionsAtTorus s K)ˣ) ^ N) ^ u j)

theorem laurent_map (S : Finset (Fin s → ℤ)) (a : (Fin s → ℤ) → K) (N : ℕ)
    (g : functionsAtTorus s K →+* L) :
    g (laurent S a N) =
      ∑ u ∈ S, g (algebraMap (Params s K) (functionsAtTorus s K) (C (a u))) *
        ∏ j, (g (algebraMap (Params s K) (functionsAtTorus s K) (X j)) ^ N) ^ u j := by
  simp only [laurent, map_sum, map_mul, map_prod]
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  change (↑(Units.map g.toMonoidHom ((coord j ^ N) ^ u j)) : L) = _
  rw [map_zpow, map_pow, Units.val_zpow_eq_zpow_val,
    Units.val_pow_eq_pow_val]
  rfl

theorem laurent_generic (S : Finset (Fin s → ℤ)) (a : (Fin s → ℤ) → K) (N : ℕ) :
    (laurent S a N).val =
      ∑ u ∈ S, algebraMap K (Functions s K) (a u) *
        ∏ j, (algebraMap (Params s K) (Functions s K) (X j) ^ N) ^ u j := by
  exact laurent_map S a N (functionsAtTorus s K).val.toRingHom

theorem laurent_special (S : Finset (Fin s → ℤ)) (a : (Fin s → ℤ) → K) (N : ℕ)
    (t : Fin s → Kˣ) : torusEval t (laurent S a N) =
      ∑ u ∈ S, a u * ∏ j, ((t j : K) ^ N) ^ u j := by
  simp only [laurent_map, torusEval_map, eval_C, eval_X]

def torusPoint (ι : K →+* L) (t : Multiplicative (Fin s → ℤ) →* Kˣ) (j : Fin s) : Lˣ :=
  Units.map ι.toMonoidHom (t (ofAdd (Pi.single j 1)))

theorem torus_value (ι : K →+* L) (t : Multiplicative (Fin s → ℤ) →* Kˣ)
    (N : ℕ) (u : Fin s → ℤ) :
    (∏ j, ((torusPoint ι t j : L) ^ N) ^ u j) = ι ((t (ofAdd u) : K) ^ N) := by
  have hu : ∑ j, u j • (Pi.single j 1 : Fin s → ℤ) = u := by
    simp_rw [← Pi.single_smul', zsmul_eq_mul, mul_one]
    funext i
    rw [Finset.sum_apply]
    exact Fintype.sum_pi_single i u
  conv_rhs => rw [← hu, ofAdd_sum, map_prod,
    show (↑(∏ j, t (ofAdd (u j • (Pi.single j 1 : Fin s → ℤ)))) : K) =
      ∏ j, (t (ofAdd (u j • (Pi.single j 1 : Fin s → ℤ))) : K) from
        map_prod (Units.coeHom _) _ _, ← Finset.prod_pow, map_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [ofAdd_zsmul, map_zpow, Units.val_zpow_eq_zpow_val, map_pow, map_zpow₀,
    ← zpow_natCast, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
  rfl


theorem specialize_relation {P : Params d K} (Y : Fin d → functionsAtTorus s K)
    (hp : aeval (fun i => (Y i).val) P = 0) (t : Fin s → Kˣ) :
    eval (fun i => torusEval t (Y i)) P = 0 := by
  let φ := eval₂Hom ((algebraMap (Params s K) (functionsAtTorus s K)).comp C) Y
  have h₁ : (functionsAtTorus s K).val.toRingHom.comp φ =
      (aeval (fun i => (Y i).val) : Params d K →ₐ[K] _).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [φ, RingHom.comp_apply, eval₂Hom_C, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_C]
      rfl
    · intro i
      simp [φ]
  have h₂ : (torusEval t).comp φ = eval (fun i => torusEval t (Y i)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [φ, torusEval_map]
    · intro i
      simp [φ]
  have hz : φ P = 0 := Subtype.ext <| (DFunLike.congr_fun h₁ P).trans hp
  rw [← h₂, RingHom.comp_apply, hz, map_zero]

variable [NumberField K] {a : Fin k → ℝ} (f : Frame a K)
    (π : (Fin k → K) →ₗ[K] (Fin d → K)) (c N : ℕ)

def coordinates (ι : K →+* L) (i : Fin d) : functionsAtTorus f.s L :=
  laurent f.support (fun u => ι (f.projected π c u i)) N

theorem coordinates_generic :
    (fun i => (coordinates f π c N f.incl.toRingHom i).val) = f.pullback π c N := by
  funext i
  exact laurent_generic _ _ _

theorem coordinates_special (ι : K →+* L) (t : Multiplicative (Fin f.s → ℤ) →* Kˣ) (i : Fin d) :
    torusEval (torusPoint ι t) (coordinates f π c N ι i) =
      ι ((∑ u ∈ f.support, ((t (ofAdd u) : K) ^ N) • f.projected π c u) i) := by
  rw [coordinates, laurent_special, Finset.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [torus_value, Pi.smul_apply, smul_eq_mul, map_mul, mul_comm]

theorem nondominant (hπ : Function.Surjective π)
    (h : ¬AlgebraicIndependent ℂ (f.pullback π c N)) (b : Fin d → K) :
    PolyThin ℚ (f.imageSet π c N b) := by
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero] at h
  push Not at h
  obtain ⟨P, hP, hp⟩ := h
  apply PolyThin.subset (closed_image f.incl.toRingHom π hπ b hp)
  rintro x ⟨t, ht⟩
  rw [← coordinates_generic] at hP
  have he := specialize_relation (coordinates f π c N f.incl.toRingHom) hP (torusPoint f.incl.toRingHom t)
  simp_rw [coordinates_special] at he
  change eval (fun i => f.incl (π (fun j => (x j : K)) i - b i)) P = 0
  simp only [ht, Pi.add_apply, add_sub_cancel_left]
  exact he

end RPH.Image
