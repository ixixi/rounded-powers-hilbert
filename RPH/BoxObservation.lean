module

public import RPH.BoxInequality
public import RPH.WeightedObservation

@[expose] public section


/-! A field observation supplies moving evaluations on every finite-dimensional
subspace. All multiplication identities are required only in the ring of germs. -/
noncomputable section
open NumberField Filter Module Height RPH.Moving RPH.Parameters RPH.GenericGerms
open RPH.GenericIndependence RPH.GenericBounds
open scoped Classical Topology
namespace RPH.Box
variable {K E Ω I : Type} [Field K] [NumberField K] [Field E] [Algebra K E]
  [Field Ω] [Algebra E Ω] [Fintype I] [Nonempty I]
  {m : ℕ → ℕ} {S : Finset (FinitePlace K)}

theorem moving_on_subspace (st : FixedST K)
    (φ : E →+* Sequences K) (hφ : ∀ a, φ (algebraMap K E a) = emit K (fun _ => a))
    (θ : Ω →+* Sequences K) (hθ : ∀ a, θ (algebraMap E Ω a) = φ a)
    (G : Sequences K →ₗ[K] (ℕ → K)) (hG : ∀ y, emit K (G y) = y)
    (hm : StrictMono m) (hs : SmallMap m φ)
    (U : Submodule E Ω) (b : Basis I E U)
    (hout : Sublinear m (fun n => outsidePlus S (fun i => G (θ (b i)) n)))
    (hg : ∀ x, linearGrowth m (fun n => logHeight₁ (G (θ x) n))) :
    MovingLower E (fun (v : Moving.Place S) (x : U) n =>
      localLog v (G (θ x) n) / (m n : ℝ)) I := by
  let _ := φ.toAlgebra
  let T : U →ₗ[E] Sequences K := {
    toFun := fun x => θ x
    map_add' := fun x y => map_add θ _ _
    map_smul' := fun a x => by
      change θ (a • x.val) = a • θ x.val
      rw [Algebra.smul_def,Algebra.smul_def,map_mul,hθ]
      rfl }
  have hT : Function.Injective T := fun x y e => Subtype.ext (θ.injective e)
  let e := LinearEquiv.ofInjective T hT
  have hu : ∀ w ∈ T.range, w ≠ 0 → IsUnit w := by
    rintro _ ⟨x,rfl⟩ hx
    exact (isUnit_iff_ne_zero.mpr
      (show x.val ≠ 0 from fun h => hx ((congrArg θ h).trans (map_zero θ)))).map θ
  choose C _ he using fun i => hg (b i)
  obtain ⟨D,hD⟩ := Finite.exists_le C
  have hh : ∀ᶠ n in atTop, ∀ i, logHeight₁ (G (θ (b i)) n) / (m n : ℝ) ≤ max 1 D :=
    eventually_all.mpr fun i => (he i).mono fun _ h => h.trans ((hD i).trans (le_max_right _ _))
  have h := stable_moving st φ hφ G hG S hm.tendsto_atTop (fun a => hs a _ (hG _).symm)
    T.range hu I (b.map e) (by simp only [Basis.map_apply]; exact hout)
    (max 1 D) (zero_lt_one.trans_le (le_max_left _ _)) (by simp only [Basis.map_apply]; exact hh)
  intro r hr
  exact h (fun v => e ∘ r v) (fun v => (hr v).map' e.toLinearMap
    (LinearMap.ker_eq_bot.mpr e.injective))

def fee (S : Finset (FinitePlace K)) (y : K) := outsidePlus S (fun _ : Unit => y)

theorem singleton_outside {T : Finset (FinitePlace K)} (hs : S ⊆ T) {x : K}
    (h : ∀ v ∉ T, v.val x = 1) :
    fee S x = ∑ v ∈ T \ S, Real.posLog (v.val x) := by
  rw [fee,outside_on hs (fun v hv (_ : Unit) => h v hv)]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨i,hi⟩ := norm_attained v.val (fun _ : Unit => x)
  rw [← hi]

theorem fees (S : Finset (FinitePlace K)) {x : I → K} (hx : ∀ i, x i ≠ 0) :
    0 ≤ outsidePlus S x ∧ outsidePlus S x ≤ ∑ i, fee S (x i) := by
  obtain ⟨T,h⟩ := units_off_finite hx
  have hS : S ⊆ S ∪ T := Finset.subset_union_left
  have hT (v : FinitePlace K) (hv : v ∉ S ∪ T) := h v (fun ht => hv (Finset.mem_union_right _ ht))
  rw [outside_on hS hT]
  refine ⟨Finset.sum_nonneg (fun _ _ => Real.posLog_nonneg),?_⟩
  have e (i) := singleton_outside hS (fun v hv => hT v hv i)
  simp_rw [e]
  rw [Finset.sum_comm (s := Finset.univ)]
  exact Finset.sum_le_sum fun v _ => pos_norm_le v.val x

theorem mul_fee (S : Finset (FinitePlace K)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    0 ≤ fee S (x*y) ∧ fee S (x*y) ≤ fee S x + fee S y := by
  obtain ⟨T,h⟩ := units_off_finite (x := fun i : Bool => if i then x else y)
    (by intro i;split <;> assumption)
  have hS : S ⊆ S ∪ T := Finset.subset_union_left
  have hT (v : FinitePlace K) (hv : v ∉ S ∪ T) := h v (fun ht => hv (Finset.mem_union_right _ ht))
  have h₁ (v : FinitePlace K) (hv : v ∉ S ∪ T) : v.val x = 1 := hT v hv true
  have h₂ (v : FinitePlace K) (hv : v ∉ S ∪ T) : v.val y = 1 := hT v hv false
  have h₃ (v : FinitePlace K) (hv : v ∉ S ∪ T) : v.val (x*y) = 1 := by
    rw [map_mul,h₁ v hv,h₂ v hv,one_mul]
  rw [singleton_outside hS h₁,singleton_outside hS h₂,singleton_outside hS h₃,
    ← Finset.sum_add_distrib]
  refine ⟨Finset.sum_nonneg (fun _ _ => Real.posLog_nonneg),Finset.sum_le_sum fun v _ => ?_⟩
  rw [map_mul]
  exact Real.posLog_mul

end RPH.Box
