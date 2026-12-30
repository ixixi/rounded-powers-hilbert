module

public import RPH.ObservedCost

@[expose] public section


/-! The monic equation is first evaluated as an identity of germs.
Only its finitely many terms have to be represented simultaneously. -/
noncomputable section
open NumberField Filter Module Height Polynomial RPH.Moving RPH.Parameters RPH.GenericGerms
open RPH.GenericIndependence RPH.GenericBounds RPH.Box RPH.GenericLaurent RPH.Laurent
open RPH.GenericObservations RPH.Projection RPH.ObservedCost
open scoped Classical Topology
namespace RPH.IntegralObservation
variable {K I R Ω : Type} [Field K] [NumberField K] [CommRing R]
  [Field Ω] [Algebra R Ω] {m : ℕ → ℕ} {S : Finset (FinitePlace K)}

theorem equation {x : Ω} (hx : IsIntegral R x) :
    ∃ d : ℕ, ∃ a : Fin (d+1) → R,
      x^(d+1) = ∑ i, algebraMap R Ω (a i) * x^i.val := by
  obtain ⟨f,hm,hf⟩ := hx
  have hn : f.natDegree ≠ 0 := by
    intro hn
    rw [Polynomial.natDegree_eq_zero] at hn
    obtain ⟨c,rfl⟩ := hn
    have hc : c = 1 := by simpa [Monic] using hm
    simp [hc] at hf
  rw [eval₂_eq_sum_range,Finset.sum_range_succ,hm.coeff_natDegree,map_one,one_mul] at hf
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [hd,add_comm,add_eq_zero_iff_eq_neg] at hf
  refine ⟨d,fun i => - f.coeff i.val,?_⟩
  simp only [map_neg,neg_mul,Finset.sum_neg_distrib]
  rw [hf,← Fin.sum_univ_eq_sum_range]

theorem sum_linear [Fintype I] (hm : StrictMono m) {u : I → ℕ → ℝ}
    (hu : ∀ i, linearGrowth m (u i)) :
    linearGrowth m (fun n => ∑ i, u i n) := by
  suffices ∀ s : Finset I, linearGrowth m (fun n => ∑ i ∈ s, u i n) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using linear_of_small (sublinear_const hm 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact linear_add (hu _) ih

theorem integral (hm : StrictMono m) (θ : Ω →+* Sequences K)
    (hcoeff : ∀ r, Growth m (θ (algebraMap R Ω r)) ∧ Low S m (θ (algebraMap R Ω r)))
    {x : Ω} (hx : IsIntegral R x) :
    Growth m (θ x) ∧ Low S m (θ x) := by
  obtain ⟨d,a,ha⟩ := equation hx
  obtain ⟨G,hG⟩ := lift_exists K
  let b (i : Fin (d+1)) := G (θ (algebraMap R Ω (a i)))
  have hb (i) : emit K (b i) = θ (algebraMap R Ω (a i)) := hG _
  have he (u : ℕ → K) (hu : emit K u = θ x) :
      ∀ᶠ n in atTop, u n^(d+1) = ∑ i, b i n * u n^i.val := by
    have h : emit K (u^(d+1)) = emit K (∑ i, b i * u^i.val) := by
      rw [map_pow,hu,← map_pow,ha,map_sum,map_sum]
      simp only [map_mul,hb,map_pow,hu]
    filter_upwards [emit_eq.mp h] with n hn
    simpa only [Pi.pow_apply,Finset.sum_apply,Pi.mul_apply] using hn
  have hi (i : Fin (d+1)) : i.val ≤ d := Nat.le_of_lt_succ i.isLt
  constructor
  · intro u hu
    have h := sum_linear hm (u := fun i n => logHeight₁ (b i n))
      (fun i => (hcoeff _).1 _ (hb i))
    let B : ℝ := ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (Fintype.card (Fin (d+1)))
    obtain ⟨C,hC,he'⟩ := linear_add (linear_of_small (sublinear_const hm B)) h
    refine ⟨C,hC,?_⟩
    filter_upwards [he u hu,he'] with n hn hbound
    exact (div_le_div_of_nonneg_right (IntegralCost.height_root (a := fun i => b i n) hi hn)
      (Nat.cast_nonneg (m n))).trans hbound
  · intro u hu
    have h : Sublinear m (fun n => ∑ i, fee S (b i n)) := by
      simpa only [Sublinear,Finset.sum_div,Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
        (fun i _ => (hcoeff _).2 _ (hb i))
    apply sublinear_squeeze h
    filter_upwards [he u hu] with n hn
    exact ⟨(IntegralCost.fee_le _ _).1,IntegralCost.fee_root S (a := fun i => b i n) hi hn⟩

theorem growth_quot {x y z : Sequences K} (hx : Growth m x) (hy : Growth m y)
    (hu : IsUnit y) (he : x = z*y) : Growth m z := by
  obtain ⟨G,hG⟩ := lift_exists K
  have hn : ∀ᶠ n in atTop, G y n ≠ 0 := unit_nonzero (by rw [hG]; exact hu)
  have hq : emit K (G y * (G y)⁻¹) = emit K 1 := by
    rw [emit_eq]
    exact hn.mono (fun n h => mul_inv_cancel₀ h)
  have hmul : z = x * emit K (G y)⁻¹ := by
    rw [map_mul,hG,map_one] at hq
    rw [he,mul_assoc,hq,mul_one]
  rw [hmul]
  refine growth_mul hx (growth_of _ ?_)
  simpa only [Pi.inv_apply,logHeight₁_inv] using hy _ (hG _)

variable {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {E : Type} [Field E]
  (f : LocalFrame a K) (P : Split (f.W c) p l)
  [Algebra (FractionRing (RingOf E f.s l)) Ω]
  [Algebra (RingOf E f.s l) Ω] [IsScalarTower (RingOf E f.s l) (FractionRing (RingOf E f.s l)) Ω]
  [FiniteDimensional (FractionRing (RingOf E f.s l)) Ω]
local notation "R₀" => RingOf E f.s l
local notation "T₀" => FractionRing (RingOf E f.s l)

set_option maxHeartbeats 600000 in
theorem costs (φ : E →+* Sequences K)
    (hm : StrictMono m) (hsmall : SmallMap m φ)
    (z : ℕ → Fin k → ℤ)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))))
    (θ : Ω →+* Sequences K) (hθ : ∀ x : R₀, θ (algebraMap R₀ Ω x) = observe f φ P z m x) :
    (∀ u, Growth m (θ u)) ∧
    (∀ S, Weighted.Admissible f S → ∀ u : Ω, IsIntegral R₀ u → Low S m (θ u)) := by
  have hR (S) (hs : Weighted.Admissible f S) (r : R₀) :
      Growth m (θ (algebraMap R₀ Ω r)) ∧ Low S m (θ (algebraMap R₀ Ω r)) := by
    rw [hθ]
    exact laurent f P hs φ hm hsmall z he r
  refine ⟨?_,fun S hs _ hi => (integral hm θ (hR S hs) hi).2⟩
  obtain ⟨S,hs⟩ := Weighted.admissible_exists f
  have hT (t : T₀) : Growth m (θ (algebraMap T₀ Ω t)) := by
    obtain ⟨u,w,hw,rfl⟩ := IsFractionRing.div_surjective R₀ t
    have hn : algebraMap R₀ T₀ w ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R₀ T₀)).mpr (nonZeroDivisors.ne_zero hw)
    have hn' : algebraMap R₀ Ω w ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply R₀ T₀ Ω]
      exact (_root_.map_ne_zero _).mpr hn
    apply growth_quot (hR S hs u).1 (hR S hs w).1 ((isUnit_iff_ne_zero.mpr hn').map θ)
    rw [← map_mul,IsScalarTower.algebraMap_apply R₀ T₀ Ω u,IsScalarTower.algebraMap_apply R₀ T₀ Ω w,
      ← map_mul,div_mul_cancel₀ _ hn]
  intro u
  obtain ⟨d,a,ha⟩ := equation (Algebra.IsIntegral.isIntegral (R := T₀) u)
  obtain ⟨G,hG⟩ := lift_exists K
  let b (i : Fin (d+1)) := G (θ (algebraMap T₀ Ω (a i)))
  have hb (i) : emit K (b i) = θ (algebraMap T₀ Ω (a i)) := hG _
  intro y hy
  have h : emit K (y^(d+1)) = emit K (∑ i, b i * y^i.val) := by
    rw [map_pow,hy,← map_pow,ha,map_sum,map_sum]
    simp only [map_mul,hb,map_pow,hy]
  have hi (i : Fin (d+1)) : i.val ≤ d := Nat.le_of_lt_succ i.isLt
  have hlin := sum_linear hm (u := fun i n => logHeight₁ (b i n)) (fun i => hT _ _ (hb i))
  let B : ℝ := ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (Fintype.card (Fin (d+1)))
  obtain ⟨C,hC,he'⟩ := linear_add (linear_of_small (sublinear_const hm B)) hlin
  refine ⟨C,hC,?_⟩
  filter_upwards [emit_eq.mp h,he'] with n hn hbound
  simp only [Pi.pow_apply,Finset.sum_apply,Pi.mul_apply] at hn
  exact (div_le_div_of_nonneg_right (IntegralCost.height_root (a := fun i => b i n) hi hn)
    (Nat.cast_nonneg (m n))).trans hbound

end RPH.IntegralObservation
