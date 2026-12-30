module

public import RPH.SimplePrimeGoal
public import RPH.SimplePrimeModel
public import RPH.SimplePrimeCount

@[expose] public section


/-! Observe the full rational function field in the same ring of germs
and specialize the reciprocal coordinate to the reciprocal integer. -/
noncomputable section
open NumberField Filter Module Height RPH.Laurent RPH.Projection RPH.Moving
open RPH.Parameters RPH.GenericGerms RPH.GenericBounds RPH.GenericLaurent RPH.GenericObservations
open RPH.GenericTranslation RPH.WeightedTranslation RPH.Weighted RPH.GenericIndependence
open RPH.Box AddMonoidAlgebra
open scoped Classical Topology
namespace RPH.SimplePrime

variable {E K : Type} [Field E] [Field K] [NumberField K] {S : Finset (FinitePlace K)}
  {k p l c : ℕ} {a : ℕ → Fin k → ℝ} (f : LocalFrame a K) (P : Split (f.W c) p l)
  (φ : E →+* Sequences K) (z : ℕ → Fin k → ℤ) {m : ℕ → ℕ}

theorem observe_units [Countable E] (ρ : K →+* E)
    (hφ : ∀ x : K, φ (ρ x) = emit K (fun _ => x))
    (hm : StrictMono m)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))))
    (hs : SmallMap m φ) :
    ∀ H : RingOf E f.s l, H ≠ 0 → IsUnit (observe f φ P z m H) := by
  let _ := ρ.toAlgebra
  let _ : CharZero E := charZero_of_injective_ringHom (algebraMap K E).injective
  obtain ⟨G,hG⟩ := lift_exists K
  intro H hH
  let u := fun i => G (φ (H.coeff i))
  have hn := Genericity.nonzero f (Specialization.fixed K) φ hφ P z hm he hs H.coeff
    (fun e => hH (AddMonoidAlgebra.ext e)) u (fun i _ => (hG _).symm)
  let w := fun n => ∑ i ∈ H.coeff.support,
    u i n * mon (atT f (m n)) (atZ f P z (m n)) i
  suffices observe f φ P z m H = emit K w by rw [this]; exact unit_of_nonzero hn
  rw [observe,evaluate]
  have eq (i : Exponent f.s l) : φ (H.coeff i) * mon (tG f m) (zG f P z m) i =
      emit K (fun n => u i n * mon (atT f (m n)) (atZ f P z (m n)) i) := by
    rw [← show emit K (u i) = φ (H.coeff i) from hG _]
    have hm' := emit_mon (fun n => atT f (m n)) (fun n => atZ f P z (m n)) i
    rw [show mon (tG f m) (zG f P z m) i = _ from hm',← map_mul]
    rfl
  simp only [eq,← map_sum]
  congr 1
  funext n
  simp [w,Finset.sum_apply]

open RPH.Series

theorem observe_reciprocal [Countable E] (ρ : K →+* E)
    (hφ : ∀ x : K, φ (ρ x) = emit K (fun _ => x))
    (hm : StrictMono m)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))))
    (hs : SmallMap m φ)
    (G : RingOf E f.s l) (hG : G ≠ 0) (b : ℕ → ℤ)
    (hb : emit K (fun n => (b n : K)) = observe f φ P z m G) :
    (∀ᶠ n in atTop, b n ≠ 0) ∧
    ∃ τ : TorusField E f.s l →+* Sequences K,
      (∀ y, τ (algebraMap (RingOf E f.s l) (TorusField E f.s l) y) = observe f φ P z m y) ∧
      τ ((algebraMap (RingOf E f.s l) (TorusField E f.s l) G)⁻¹) =
        emit K (fun n => (b n : K)⁻¹) := by
  let R := RingOf E f.s l
  let Ω := TorusField E f.s l
  have h := observe_units f P φ z ρ hφ hm he hs
  let τ := Series.observed _ h
  have hτ (y) : τ (algebraMap R Ω y) = observe f φ P z m y := by
    unfold τ Series.observed
    exact IsLocalization.lift_eq _ _
  have hn : ∀ᶠ n in atTop, b n ≠ 0 := by
    have hu : IsUnit (emit K (fun n => (b n : K))) := hb.symm ▸ h G hG
    filter_upwards [unit_nonzero hu] with n hn
    exact fun hh => hn (by rw [hh,Int.cast_zero])
  refine ⟨hn,τ,hτ,?_⟩
  have hu : IsUnit (τ (algebraMap R Ω G)) := by rw [hτ]; exact h G hG
  apply hu.mul_left_cancel
  rw [← map_mul,mul_inv_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective R Ω)).mpr hG),
    map_one,hτ,← hb,← map_mul,← map_one (emit K)]
  apply emit_eq.mpr
  filter_upwards [hn] with n hn
  exact (mul_inv_cancel₀ (Int.cast_ne_zero.mpr hn)).symm

end RPH.SimplePrime
