module

public import RPH.Weighted

@[expose] public section


/-! Evaluation of an inverse-translated row on an actual integral sequence. -/
noncomputable section
open NumberField Filter Module RPH.Laurent RPH.Projection RPH.Moving
open RPH.GenericWeights RPH.GenericJet RPH.GenericPositive RPH.GenericLinear
open RPH.Parameters RPH.GenericGerms RPH.GenericBounds RPH.GenericLaurent RPH.GenericObservations
open RPH.GenericTranslation RPH.WeightedTranslation RPH.Weighted
open AddMonoidAlgebra
open scoped Classical Topology
namespace RPH.WeightedObservation
variable {k p l c : ℕ} {K E : Type} [Field K] [NumberField K] [Field E] [Algebra K E]
    {a : ℕ → Fin k → ℝ} (f : LocalFrame a K) (P : Split (f.W c) p l)
    {S : Finset (FinitePlace K)} (φ : E →+* Sequences K)
    (z : ℕ → Fin k → ℤ) {m : ℕ → ℕ}

theorem observed_affine (m : ℕ → ℕ) (w : Moving.Place S) (j : Fin l) :
    let _ := φ.toAlgebra
    observe f φ P z m ((transform f E P w).symm (affineMon E f.s j)) =
      shift (chartAt f E P w) (tG f m) (zG f P z m) j := by
  intro _
  rw [transform,translate_symm,translate_apply,forward_affine,observe,map_add,eval_affine,
    map_sum,shift]
  simp only [Pi.neg_apply,neg_smul,map_neg,Finset.sum_neg_distrib,← sub_eq_add_neg]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  rw [Algebra.smul_def,map_mul,eval_constant,eval_torus]
  rfl

theorem local_value (hφ : ∀ a, φ (algebraMap K E a) = emit K (fun _ => a))
    (m : ℕ → ℕ) (w : Moving.Place S) (v : RPH.Place K) (hw : absolute w = placeOf f v)
    (x : Exponent f.s l) :
    observe f φ P z m ((transform f E P w).symm (single x 1)) =
      emit K (fun n => mon (atT f (m n)) (atU f P z (m n) v)
        (ofLex (ofLex x).1,ofLex (ofLex x).2)) := by
  let u := ofLex (ofLex x).1
  let I := ofLex (ofLex x).2
  have ht : observe f φ P z m ((transform f E P w).symm (torusMon E l u)) = tG f m u := by
    rw [transform,translate_symm,translate_apply,forward_torus,observe,eval_torus]
  have ha (j : Fin l) : observe f φ P z m ((transform f E P w).symm (affineMon E f.s j)) =
      emit K (fun n => atU f P z (m n) v j) := by
    let _ := φ.toAlgebra
    rw [observed_affine f P φ z m w,chartAt_eq f P hw,emit_shift f φ hφ]
  rw [show single x (1:E) = mon (torusMon E l) (affineMon E f.s) (u,I) from (mon_eq E u I).symm]
  conv_rhs => rw [← emit_mon (fun n => atT f (m n)) (fun n => atU f P z (m n) v)]
  simp only [mon,powProduct,map_mul,map_prod,map_pow,ha,ht]
  rfl

theorem local_upper (hφ : ∀ a, φ (algebraMap K E a) = emit K (fun _ => a))
    (hm : StrictMono m)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))))
    (hu : ∀ F, F ≠ 0 → IsUnit (observe f φ P z m F))
    (w : Moving.Place S) (x : Exponent f.s l)
    {y : ℕ → K} (hy : emit K y = observe f φ P z m ((transform f E P w).symm (single x 1)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, localLog w (y n) / (m n : ℝ) ≤ omega f l w x + ε := by
  obtain ⟨v,hv⟩ := represents_all f w
  let I := ofLex (ofLex x).2
  have hs := translated_small f P hm z he v I
  rw [← hv] at hs
  have hs' := Sublinear.const_mul hs (weight w / (Module.finrank ℚ K:ℝ))
  have hp : 0 < weight w := by
    cases w with
    | inl w => change 0 < (w.mult:ℝ); exact_mod_cast InfinitePlace.mult_pos (w := w)
    | inr => exact zero_lt_one
  have hd : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  have hn : ∀ᶠ n in atTop, y n ≠ 0 := by
    apply unit_nonzero
    rw [hy]
    exact hu _ ((map_ne_zero_iff _ (transform f E P w).symm.injective).mpr
      (single_ne_zero.mpr one_ne_zero))
  have hval := emit_eq.mp (hy.trans (local_value f P φ z hφ m w v hv x))
  filter_upwards [hs'.eventually (gt_mem_nhds hε), hm.tendsto_atTop.eventually
    (eventually_gt_atTop 0),hn,hval] with n hn hm' hx hval
  rw [hval,mon] at hx ⊢
  have hz : powProduct (atU f P z (m n) v) I ≠ 0 := right_ne_zero_of_mul hx
  rw [atT,localLog_mul w (pow_ne_zero _ (value_ne f _)) hz,local_pow,add_div,
    mul_div_cancel_left₀ _ (by exact_mod_cast hm'.ne' : (m n:ℝ) ≠ 0)]
  apply add_le_add le_rfl
  refine le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) hn.le
  rw [localLog,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg hp.le hd.le)

end RPH.WeightedObservation
