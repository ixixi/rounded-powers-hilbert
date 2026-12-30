module

public import RPH.KummerDual
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public section


/-! Kummer characters on a tuple of roots in a Galois extension. -/
noncomputable section
open scoped Classical
open Multiplicative
namespace RPH.Kummer
variable {s n : ℕ} {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω]
    {ζ : L} {t : Lattice s →* Lˣ} {r : Fin s → Ωˣ}

def lifted (t : Lattice s →* Lˣ) (r : Fin s → Ωˣ) (n : ℕ) :=
  ∀ i, (r i : Ω)^n = algebraMap L Ω ↑(t (ofAdd (Pi.single i 1)))

def monomial (r : Fin s → Ωˣ) (u : Fin s → ℤ) : Ωˣ := ∏ i, r i ^ u i

theorem root_power (hr : lifted t r n) (u : Fin s → ℤ) :
    (monomial r u : Ω) ^ n = algebraMap L Ω ↑(t (ofAdd u)) := by
  have hu : ∑ j, u j • (Pi.single j 1 : Fin s → ℤ) = u := by
    simp_rw [← Pi.single_smul',zsmul_eq_mul,mul_one]
    funext i
    rw [Finset.sum_apply]
    exact Fintype.sum_pi_single i u
  let f := (algebraMap L Ω).toMonoidHom.comp ((Units.coeHom L).comp t)
  change (Units.coeHom Ω (∏ i, r i ^ u i))^n = f (ofAdd u)
  conv => rhs; rw [← hu,ofAdd_sum,map_prod]
  rw [map_prod,← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [ofAdd_zsmul, ← map_pow, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  change ↑((r i ^ n) ^ u i) = algebraMap L Ω ↑(t (ofAdd (Pi.single i 1) ^ u i))
  rw [map_zpow,Units.val_zpow_eq_zpow_val,Units.val_pow_eq_pow_val,hr i,
    Units.val_zpow_eq_zpow_val,map_zpow₀]

def act (σ : Gal(Ω/L)) : Ωˣ →* Ωˣ := Units.map σ.toAlgHom.toMonoidHom

theorem act_val (σ : Gal(Ω/L)) (x : Ωˣ) : (act σ x : Ω) = σ x := rfl

theorem rigid [NeZero n] (hz : IsPrimitiveRoot ζ n) (x : Ωˣ) (hx : x^n = 1)
    (σ : Gal(Ω/L)) : act σ x = x := by
  have h := hz.map_of_injective (algebraMap L Ω).injective
  have he : (x : Ω)^n = 1 := by rw [← Units.val_pow_eq_pow_val,hx,Units.val_one]
  obtain ⟨i,_,hi⟩ := h.eq_pow_of_pow_eq_one he
  apply Units.ext
  rw [act_val,← hi,map_pow,σ.commutes]

theorem ratio_pow (hr : lifted t r n) (σ : Gal(Ω/L)) (i : Fin s) :
    (act σ (r i) / r i)^n = 1 := by
  rw [div_pow,div_eq_one]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,act_val,← map_pow,hr,σ.commutes]

def representation [NeZero n] (hz : IsPrimitiveRoot ζ n) (hr : lifted t r n) :
    Gal(Ω/L) →* Characters s n Ω where
  toFun σ i := ⟨act σ (r i) / r i,(mem_rootsOfUnity n _).mpr (ratio_pow hr σ i)⟩
  map_one' := by
    funext i
    apply Subtype.ext
    exact div_self' (r i)
  map_mul' σ τ := by
    funext i
    apply Subtype.ext
    change act σ (act τ (r i)) / r i = act σ (r i) / r i * (act τ (r i) / r i)
    have h := rigid hz _ (ratio_pow hr τ i) σ
    rw [map_div] at h
    rw [← h]
    rw [mul_comm, div_mul_div_cancel]

theorem pairing_eq [NeZero n] (hz : IsPrimitiveRoot ζ n) (hr : lifted t r n)
    (u : Fin s → ℤ) (σ : Gal(Ω/L)) :
    pairing u (representation hz hr σ) = act σ (monomial r u) / monomial r u := by
  unfold pairing monomial
  rw [map_prod,← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact (div_zpow (act σ (r i)) (r i) (u i)).trans (by rw [map_zpow])

theorem annihilates [NeZero n] [IsGalois L Ω] (hz : IsPrimitiveRoot ζ n) (hr : lifted t r n)
    (u : Fin s → ℤ) :
    (∀ x ∈ (representation hz hr).range, pairing u x = 1) ↔ ∃ y : Lˣ, t (ofAdd u) = y ^ n := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (K := Ω) (k := L)
      (monomial r u : Ω)).mpr (by
      intro σ
      have h1 := h _ (MonoidHom.mem_range.mpr ⟨σ,rfl⟩)
      rw [pairing_eq,div_eq_one] at h1
      exact congrArg Units.val h1)
    have ha0 : a ≠ 0 := fun he => (monomial r u).ne_zero (by rw [← ha,he,map_zero])
    refine ⟨Units.mk0 a ha0,Units.ext ((algebraMap L Ω).injective ?_)⟩
    rw [Units.val_pow_eq_pow_val,map_pow,Units.val_mk0,ha,root_power hr]
  rintro ⟨y,hy⟩ x ⟨σ,rfl⟩
  let z := Units.map (algebraMap L Ω).toMonoidHom y
  have he : (monomial r u / z)^n = 1 := by
    rw [div_pow,div_eq_one]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,root_power hr,hy,Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val,map_pow]
    rfl
  have hz' : act σ z = z := Units.ext (σ.commutes y)
  have h1 := rigid hz _ he σ
  rw [map_div,hz',div_left_inj] at h1
  rw [pairing_eq,div_eq_one,h1]

theorem full_iff [NeZero n] [IsGalois L Ω] (hz : IsPrimitiveRoot ζ n) (hr : lifted t r n) :
    (representation hz hr).range = ⊤ ↔ KummerTest t n := by
  have hz' := hz.map_of_injective (algebraMap L Ω).injective
  obtain ⟨z,hzv⟩ := hz'.isUnit (NeZero.ne _)
  have hu : IsPrimitiveRoot z n := IsPrimitiveRoot.coe_units_iff.mp (by rw [hzv]; exact hz')
  rw [annihilator hu]
  exact ⟨fun h u y hy => h u ((annihilates hz hr u).mpr ⟨y,hy⟩),fun h u ha => by
    obtain ⟨y,hy⟩ := (annihilates hz hr u).mp ha
    exact h u _ hy⟩

end RPH.Kummer
