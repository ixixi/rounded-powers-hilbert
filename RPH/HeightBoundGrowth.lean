module

public import RPH.ModelHeightEstimate

@[expose] public section


/-! Comparing sums of coordinate heights with tuple heights.
All heights in this file before division by the field degree are
relative logarithmic heights over K. -/
noncomputable section
open NumberField Height Filter
open RPH.Projection RPH.GenericBounds RPH.GenericWeights RPH.Parameters RPH.GenericGerms
open scoped Classical Topology
namespace RPH.ModelHeight.HeightBound
variable {K I : Type} [Field K] [NumberField K] [Fintype I] {m : ℕ → ℕ}

def affine (v : I → K) : ℝ := logHeight (fun i : Option I => i.elim 1 v)

def pairs (v : I → K) : ℝ := ∑ i, logHeight₁ (v i)

theorem affine_nonneg (v : I → K) : 0 ≤ affine v := logHeight_nonneg _

theorem pairs_nonneg (v : I → K) : 0 ≤ pairs v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem single_le (v : I → K) (i : I) : logHeight₁ (v i) ≤ affine v := by
  rw [logHeight₁_eq_logHeight]
  have he : (fun j : Option I => j.elim 1 v) ∘ ![some i,none] = ![v i,1] := by
    funext j; fin_cases j <;> rfl
  rw [← he]
  exact logHeight_comp_le _ _

theorem pairs_le (v : I → K) : pairs v ≤ Fintype.card I * affine v := by
  simpa only [pairs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => single_le v i)

theorem affine_le (v : I → K) : affine v ≤ pairs v := by
  refine (Bounds.tuple_bound (fun i : Option I => i.elim 1 v)).trans ?_
  rw [Fintype.sum_option]
  change logHeight₁ (1 : K) + ∑ i, logHeight₁ (v i) ≤ _
  rw [logHeight₁_one,zero_add]
  exact le_rfl

theorem affine_growth (hm : StrictMono m) (v : ℕ → I → K)
    (h : ∀ i, linearGrowth m (fun n => logHeight₁ (v n i))) :
    linearGrowth m (fun n => affine (v n)) :=
  linear_mono (IntegralObservation.sum_linear hm (u := fun i n => logHeight₁ (v n i)) h)
    (fun _ => affine_le _)

variable {k l p c : ℕ} {a : ℕ → Fin k → ℝ} (f : LocalFrame a K) (P : Split (f.W c) p l)

def torus (n : ℕ) (i : Fin f.s) : K := atT f n (direction (i,true))

theorem torus_growth (hm : StrictMono m) : linearGrowth m (fun n => affine (torus f (m n))) := by
  apply affine_growth hm
  intro i
  simp only [torus,atT,logHeight₁_pow,mul_comm (m _ : ℝ)]
  exact linear_scale (linear_time hm) (by positivity)

theorem generator_pos (i : Fin f.s) : 0 < logHeight₁ (f.value (direction (i,true))) := by
  let u := direction (i,true)
  have hne : u i ≠ 0 := by simp [u,direction]
  by_contra! h
  have hf : {y : K | logHeight₁ y ≤ 0}.Finite := finite_setOfPred_logHeight₁_le K 0
  have ht : Set.MapsTo (fun n : ℕ => f.value u ^ n) Set.univ {y : K | logHeight₁ y ≤ 0} := by
    intro n _
    change logHeight₁ (f.value u ^ n) ≤ 0
    rw [logHeight₁_pow]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
  obtain ⟨n,_,r,_,hnr,he⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo ht hf
  have hu (d : ℕ) : f.value (d • u) = f.value u ^ d := by
    rw [LocalFrame.value,ofAdd_nsmul,map_pow]
    rfl
  rw [← hu,← hu] at he
  have hc := congrFun (f.value_injective he) i
  simp only [Pi.smul_apply,nsmul_eq_mul] at hc
  exact hnr (by exact_mod_cast mul_right_cancel₀ hne hc)

/-- A sublinear sum of parameter heights is eventually absorbed by even
one nonconstant torus coordinate. -/
theorem absorbs (hpos : 0 < f.s) (hm : StrictMono m) {b : ℕ → ℝ} (hb : Sublinear m b) :
    ∀ᶠ n in atTop, b n ≤ affine (torus f (m n)) := by
  let i : Fin f.s := ⟨0,hpos⟩
  filter_upwards [hb.eventually (gt_mem_nhds (generator_pos f i)),
    hm.tendsto_atTop.eventually (eventually_gt_atTop 0)] with n h h'
  refine le_trans ?_ (single_le _ i)
  rw [torus,atT,logHeight₁_pow,mul_comm]
  exact (div_le_iff₀ (by exact_mod_cast h' : (0:ℝ) < m n)).mp h.le

variable {U W : Type} [Fintype U] [Fintype W]

/-- Use the sum of the three absolute heights. -/
def cost (b : ℝ) (t : U → K) (z : W → K) : ℝ :=
  1 + b / Module.finrank ℚ K + affine t / Module.finrank ℚ K + affine z / Module.finrank ℚ K

theorem compare (b x h : ℝ) (t : U → K) (z : W → K)
    (hb : 0 ≤ b) (hx : 0 ≤ x) (ht : x ≤ affine t)
    (he : (Module.finrank ℚ K : ℝ) * h = x + (pairs t + pairs z)) :
    0 ≤ h ∧ h ≤ (1 + Fintype.card U + Fintype.card W : ℝ) * cost b t z := by
  have hD : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  have hp := affine_nonneg t
  have hq := affine_nonneg z
  have ht' : affine t ≤ (Module.finrank ℚ K : ℝ) * cost b t z := by
    rw [← div_le_iff₀' hD]
    unfold cost
    linarith [div_nonneg hb hD.le,div_nonneg hq hD.le]
  have hz' : affine z ≤ (Module.finrank ℚ K : ℝ) * cost b t z := by
    rw [← div_le_iff₀' hD]
    unfold cost
    linarith [div_nonneg hb hD.le,div_nonneg hp hD.le]
  constructor
  · exact nonneg_of_mul_nonneg_right (he.ge.trans' (add_nonneg hx
      (add_nonneg (pairs_nonneg t) (pairs_nonneg z)))) hD
  apply le_of_mul_le_mul_left _ hD
  rw [he]
  refine (add_le_add (ht.trans ht') (add_le_add
    ((pairs_le t).trans (mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg _)))
    ((pairs_le z).trans (mul_le_mul_of_nonneg_left hz' (Nat.cast_nonneg _))))).trans ?_
  exact le_of_eq (by ring)

theorem cost_growth (hm : StrictMono m) {b : ℕ → ℝ} (hb : Sublinear m b)
    (z : ℕ → Fin k → ℤ)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c)))) :
    linearGrowth m (fun n => cost (b n) (torus f (m n)) (atZ f P z (m n))) := by
  have hdiv {x : ℕ → ℝ} (h : linearGrowth m x) :
      linearGrowth m (fun n => x n / (Module.finrank ℚ K : ℝ)) := by
    simp_rw [div_eq_inv_mul]
    exact linear_scale h (by positivity)
  exact linear_add (linear_add (linear_add (linear_of_small (sublinear_const hm 1))
    (hdiv (linear_of_small hb))) (hdiv (torus_growth f hm)))
    (hdiv (affine_growth hm (fun n => atZ f P z (m n)) (integer_growth f P z hm he)))

end RPH.ModelHeight.HeightBound
