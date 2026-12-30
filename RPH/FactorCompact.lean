module

public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Normalize

@[expose] public section


/-! The coefficient maximum norm of a product is bounded below uniformly
in bounded degrees, by compactness of two real coefficient spheres. -/
noncomputable section
open Polynomial
namespace RPH.Factor
variable {N : ℕ}

abbrev VectorBox (N : ℕ) := Fin (N+1) → ℝ

def convolution (v w : VectorBox N) : VectorBox (N+N) :=
  toFn (N+N+1) (ofFn (N+1) v * ofFn (N+1) w)

theorem continuous_convolution :
    Continuous (fun x : VectorBox N × VectorBox N => convolution x.1 x.2) := by
  have h (i : ℕ) : Continuous (fun v : VectorBox N => (ofFn (N+1) v).coeff i) :=
    ((lcoeff ℝ i).comp (ofFn (N+1))).continuous_of_finiteDimensional
  apply continuous_pi
  intro i
  change Continuous (fun x : VectorBox N × VectorBox N =>
    (ofFn (N+1) x.1 * ofFn (N+1) x.2).coeff i.val)
  simp_rw [coeff_mul]
  exact continuous_finsetSum _ (fun t _ =>
    ((h t.1).comp continuous_fst).mul ((h t.2).comp continuous_snd))

theorem convolution_ne {v w : VectorBox N} (hv : v ≠ 0) (hw : w ≠ 0) :
    convolution v w ≠ 0 := by
  have hn (x : VectorBox N) (h : x ≠ 0) : ofFn (N+1) x ≠ 0 :=
    fun e => h (injective_ofFn _ (e.trans (map_zero _).symm))
  have hd := natDegree_mul_le (p := ofFn (N+1) v) (q := ofFn (N+1) w)
  have hx := ofFn_natDegree_lt (Nat.succ_pos N) v
  have hy := ofFn_natDegree_lt (Nat.succ_pos N) w
  have hp : (ofFn (N+1) v * ofFn (N+1) w).natDegree < N+N+1 :=
    Nat.lt_succ_of_le (hd.trans (Nat.add_le_add (Nat.le_of_lt_succ hx) (Nat.le_of_lt_succ hy)))
  intro he
  apply mul_ne_zero (hn v hv) (hn w hw)
  rw [← ofFn_comp_toFn_eq_id_of_natDegree_lt hp]
  exact (congrArg (ofFn (N+N+1)) he).trans (map_zero _)

theorem compact_bound (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (v w : VectorBox N),
      c * (‖v‖ * ‖w‖) ≤ ‖convolution v w‖ := by
  let S := Metric.sphere (0 : VectorBox N) 1
  have hc : IsCompact (S ×ˢ S) := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have hS (v : VectorBox N) : v ∈ S ↔ ‖v‖ = 1 := by simp [S]
  have hm : (1 : VectorBox N) ∈ S := (hS _).mpr norm_one
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,h⟩ := hc.exists_isMinOn ⟨(1,1),hm,hm⟩
    continuous_convolution.norm.continuousOn
  refine ⟨‖convolution x y‖,norm_pos_iff.mpr (convolution_ne
    (norm_ne_zero_iff.mp (by rw [(hS x).mp hx]; exact one_ne_zero))
    (norm_ne_zero_iff.mp (by rw [(hS y).mp hy]; exact one_ne_zero))),fun v w => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  by_cases hw : w = 0
  · simp [hw]
  have hn (z : VectorBox N) (hz : z ≠ 0) : ‖z‖⁻¹ • z ∈ S := by
    rw [hS,norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have he : ‖convolution x y‖ ≤ ‖convolution (‖v‖⁻¹ • v) (‖w‖⁻¹ • w)‖ :=
    h (a := (‖v‖⁻¹ • v,‖w‖⁻¹ • w)) ⟨hn v hv,hn w hw⟩
  have hs : convolution (‖v‖⁻¹ • v) (‖w‖⁻¹ • w) = (‖v‖ * ‖w‖)⁻¹ • convolution v w := by
    simp only [convolution,map_smul,smul_mul_assoc,mul_smul_comm,smul_smul,mul_inv]
    rw [mul_comm]
  rw [hs,norm_smul,norm_inv,Real.norm_of_nonneg (by positivity),← div_eq_inv_mul] at he
  exact (le_div_iff₀ (mul_pos (norm_pos_iff.mpr hv) (norm_pos_iff.mpr hw))).mp he

end RPH.Factor
