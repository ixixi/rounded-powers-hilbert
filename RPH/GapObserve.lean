module

public import RPH.GapProjection
public import RPH.SimplePrimeFixed
public import RPH.Applications

@[expose] public section


/-! Observation of the gap polynomial along any subsequence with fixed trace errors. -/
noncomputable section
open Filter RPH.Laurent RPH.GenericLaurent RPH.Projection RPH.GenericGerms
open RPH.GenericObservations RPH.GenericBounds
open scoped Classical
namespace RPH.SimplePrime.Gap

variable {K : Type} [Field K] [NumberField K] {x : K} {k c p : ℕ}
  {a : ℕ → Fin k → ℝ} (f : LocalFrame a K) (hi : IsIntegral ℤ x)
  {w : Roots x → Fin f.s → ℤ} (hw : ∀ i, f.value (w i) = i.val ^ f.M)
  (P : Split (f.W c) p 0) (z : ℕ → Fin k → ℤ) (m : ℕ → ℕ)

include hw in
theorem observe_monomial (i : Roots x) :
    observe f (constantGerm K) P z m (monomial x w c i) =
      emit K (fun n => i.val ^ (f.M * m n + c)) := by
  rw [monomial_eq,map_mul,observe,eval_constant,eval_torus]
  change emit K (fun _ => i.val ^ c) * emit K (fun n => f.value (w i) ^ m n) = _
  rw [← map_mul]
  refine congrArg (emit K) (funext fun n => ?_)
  rw [Pi.mul_apply,hw,← pow_mul,mul_comm,pow_add]

include hi hw in
theorem observe_H (b₁ b₂ : ℤ) :
    emit K (fun n => (((tr x (2 * (f.M * m n + c)) + b₂) -
      (tr x (f.M * m n + c) + b₁) ^ 2 : ℤ) : K)) =
    observe f (constantGerm K) P z m (H x w c b₁ b₂) := by
  let _ := f.galois
  simp only [H,map_sub,map_add,map_pow,map_sum,map_intCast,observe_monomial f hw P z m]
  simp only [
    ← map_pow (emit K),← map_sum (emit K),← map_intCast (emit K),← map_add (emit K),
    ← map_sub (emit K)]
  refine congrArg (emit K) (funext fun n => ?_)
  simp only [Pi.sub_apply,Pi.add_apply,Pi.pow_apply,Finset.sum_apply,Pi.intCast_apply,
    Int.cast_sub,Int.cast_add,Int.cast_pow,tr_cast hi]
  simp_rw [← pow_mul,mul_comm (f.M * m n + c) 2]

theorem gap_error (β : ℝ) (x : K) (n : ℕ) :
    Applications.gap β n =
      (tr x (2*n) + b β x (2*n)) - (tr x n + b β x n) ^ 2 := by
  simp [Applications.gap,b]

include hi hw in
theorem observe_gap (β : ℝ) {b₁ b₂ : ℤ}
    (h₁ : ∀ᶠ n in atTop, b β x (f.M*m n+c) = b₁)
    (h₂ : ∀ᶠ n in atTop, b β x (2*(f.M*m n+c)) = b₂) :
    emit K (fun n => (Applications.gap β (f.M*m n+c) : K)) =
    observe f (constantGerm K) P z m (H x w c b₁ b₂) := by
  rw [← observe_H f hi hw]
  apply emit_eq.mpr
  filter_upwards [h₁,h₂] with n h₁ h₂
  rw [gap_error β x,h₁,h₂]

end RPH.SimplePrime.Gap
