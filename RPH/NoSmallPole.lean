module

public import RPH.BoxWeighted
public import RPH.Power

@[expose] public section


/-! The width tends to infinity before powers are compared. The choice of
basis, places and the upper bound for its local costs precedes the power. -/
noncomputable section
open NumberField Filter Module RPH.Moving RPH.Parameters RPH.GenericGerms
open RPH.GenericIndependence RPH.Laurent RPH.Projection RPH.GenericLaurent
open scoped Classical Topology
namespace RPH.Box
variable {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {K E Ω : Type} [Field K] [NumberField K]
  [Field E] [Algebra K E] [Field Ω] {m : ℕ → ℕ} {S : Finset (FinitePlace K)}
  (f : LocalFrame a K) (P : Split (f.W c) p l)
  [Algebra (FractionRing (RingOf E f.s l)) Ω]
  [Algebra E Ω] [IsScalarTower E (FractionRing (RingOf E f.s l)) Ω]
  [Algebra (RingOf E f.s l) Ω] [IsScalarTower (RingOf E f.s l) (FractionRing (RingOf E f.s l)) Ω]
  [FiniteDimensional (FractionRing (RingOf E f.s l)) Ω]
local notation "R₀" => RingOf E f.s l
local notation "T₀" => FractionRing (RingOf E f.s l)

set_option maxHeartbeats 900000 in
theorem no_small_pole (hpos : 0 < f.s) (hs : Weighted.Admissible f S)
    (st : FixedST K) (φ : E →+* Sequences K) (hφ : ∀ a, φ (algebraMap K E a) = emit K (fun _ => a))
    (hm : StrictMono m) (hsmall : SmallMap m φ)
    (z : ℕ → Fin k → ℤ)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))))
    (hu : ∀ F, F ≠ 0 → IsUnit (observe f φ P z m F))
    (θ : Ω →+* Sequences K) (hθ : ∀ x : R₀, θ (algebraMap R₀ Ω x) = observe f φ P z m x)
    (hg : ∀ u, Growth m (θ u))
    (hout : ∀ u : Ω, u ≠ 0 → IsIntegral R₀ u → Low S m (θ u))
    {F : R₀} (hF : Prime F) (v : AddValuation Ω (WithTop ℤ))
    (hR : ∀ r : R₀, 0 ≤ v (algebraMap R₀ Ω r))
    (hc : ∀ g : R₀, ¬F ∣ g → v (algebraMap R₀ Ω g) = 0)
    {e : ℕ} (he' : 0 < e) (hv : v (algebraMap R₀ Ω F) = ((e : ℤ) : WithTop ℤ))
    {ξ : Ω} (hξ : v ξ = (↑(-1 : ℤ) : WithTop ℤ)) (hp : Low S m (θ ξ)) : False := by
  obtain ⟨t,b,hb,ht⟩ := Power.laurent Ω hF v hR hc hv
  have ht' : Nonempty ↥t := by
    apply Fintype.card_pos_iff.mp
    rw [← finrank_eq_card_basis b]
    exact Module.finrank_pos
  obtain ⟨G,hG⟩ := lift_exists K
  let R := (Fintype.card ↥t : ℝ) * ∑ w, limitCost S m θ G b w
  have hw := Weighted.positive f P hs hF.ne_zero hF.not_isUnit
  obtain ⟨n,hn⟩ := exists_nat_gt (R / Weighted.total f P S F)
  obtain ⟨g,hdiv,ζ,d,A,hζ,_,_,hle,hA,hclear,_⟩ :=
    ht ξ hξ ((n+1)*e) (Nat.mul_pos (Nat.succ_pos _) he')
  have hd := Nat.le_of_mul_le_mul_right hle he'
  have hξ' : ξ ≠ 0 := v.ne_top_iff.mp (by rw [hξ]; simp)
  have hg' : algebraMap R₀ Ω g ≠ 0 := v.ne_top_iff.mp (by rw [hc g hdiv];simp)
  have hz : ζ ≠ 0 := by rw [hζ]; exact mul_ne_zero hg' (pow_ne_zero _ hξ')
  have hu' (x : Ω) (hx : x ≠ 0) : IsUnit (θ x) := (isUnit_iff_ne_zero.mpr hx).map θ
  have hζ' : Low S m (θ ζ) := by
    rw [hζ,map_mul,map_pow]
    exact low_mul (hu' _ hg') ((hu' _ hξ').pow _) (hout _ hg' isIntegral_algebraMap)
      (low_pow (hu' _ hξ') hp _)
  let D : Data f.s l E ↥t Ω := ⟨b,ζ,F,d,A,hF,hA,hclear⟩
  have hbound : d * Weighted.total f P S F ≤ R :=
    weighted_bound f P D hpos hs st φ hφ hm hsmall z he hu θ hθ G hG hg hout hb hz hζ'
  exact ((div_lt_iff₀ hw).mp hn).not_ge (le_trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show n ≤ d by omega)) hw.le) hbound)

end RPH.Box
