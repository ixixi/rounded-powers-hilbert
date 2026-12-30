module

public import RPH.FactorPlaces
public import RPH.IrreducibleRoots
public import RPH.BasisVolume

@[expose] public section


/-! An additive logarithmic bound for each monic factor and its
application to the trace polynomial, using the volume proof of the
small integral basis. -/
noncomputable section
open Polynomial Height Filter
namespace RPH.Factor
variable {k : ℕ} {a : Fin k → ℝ}

theorem monic_height_add (k D : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F G : Family k ℚ, F.Monic → G.Monic → G ∣ F →
      totalDegree F ≤ D → polyHeight G ≤ polyHeight F + C := by
  obtain ⟨c,hc,h⟩ := infinite_multiply k D
  refine ⟨max 0 (-Real.log c),le_max_left _ _,fun F G hf hg hd hF => ?_⟩
  have hfin := finitePart_le hf hg hd
  obtain ⟨P,rfl⟩ := hd
  have hp := hg.of_mul_monic_left hf
  have harch : c * maximum Rat.infinitePlace.val G ≤ maximum Rat.infinitePlace.val (G*P) :=
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right
      (zero_le_one.trans (maximum_ge hg _)) (maximum_ge hp _)) hc.le).trans
        (h G P hg hp hF Rat.infinitePlace)
  have he : c * mulHeight (coeffTuple G) ≤ mulHeight (coeffTuple (G*P)) := by
    rw [mulHeight_places hg,mulHeight_places hf,← mul_assoc]
    exact mul_le_mul harch hfin (finitePart_nonneg hg) (zero_le_one.trans (maximum_ge hf _))
  have hl := Real.log_le_log (mul_pos hc (mulHeight_pos _)) he
  rw [Real.log_mul hc.ne' (mulHeight_pos _).ne'] at hl
  simp only [polyHeight,Module.finrank_self,Nat.cast_one,div_one,logHeight_eq_log_mulHeight]
  linarith [le_max_right 0 (-Real.log c)]

theorem rational_roots (h : IrreducibleRoots a) : Conjugate.RationalRoots a := by
  intro D hD
  obtain ⟨C,_,hb⟩ := monic_height_add k D
  obtain ⟨η,hη,hN⟩ := h D hD
  refine ⟨η/2,half_pos hη,?_⟩
  filter_upwards [hN,eventual_linear_bound C (half_pos hη)] with m hm hlin
  intro z Q _ hd hq _ hn hc y hy
  obtain ⟨P,hp,hdiv,hi,hy'⟩ := irreducible_at_root hq hy
  apply hm z P (eligible hp hdiv hn hy') ((dvd_degree hq.ne_zero hdiv).trans hd) hi _ y hy'
  linarith [hb Q P hq hp hdiv hd]

theorem root_exclusion (h : IrreducibleRoots a) : RootExclusion a :=
  BasisVolume.reduction (rational_roots h)

end RPH.Factor
