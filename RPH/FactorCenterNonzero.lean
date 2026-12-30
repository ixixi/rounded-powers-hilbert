module

public import RPH.FactorGeneric
public import RPH.FactorTemplate
public import RPH.FixedSpecialization

@[expose] public section


/-! Nonvanishing for general centres. The rational argument uses small
parameters and dominance. The transfer to a varying coefficient field
uses the product over all its embeddings and only a degree bound. -/
noncomputable section
open Filter Polynomial Height
open scoped Classical Topology
namespace RPH.Factor
open Parameters GenericGerms Series Bounds
variable {k D : ℕ} {a : ℕ → Fin k → ℝ} {K : Type} [Field K] [NumberField K]

def RationalNonzeroAt (a : ℕ → Fin k → ℝ) : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∃ η : ℝ, 0 < η ∧ ∀ᶠ m : ℕ in atTop,
    ∀ (z : Fin k → ℤ) (Q : Params k ℚ), Q.totalDegree ≤ D → Q ≠ 0 →
      logErrorAt a m z + polyHeight (C Q) ≤ η*m →
        MvPolynomial.eval (fun i => (z i : ℚ)) Q ≠ 0

theorem nonzero_subsequenceAt {f : LocalFrame a K} (hcap : Captures f)
    {m : ℕ → ℕ} {z : ℕ → Fin k → ℤ} {Q : ℕ → Params k ℚ}
    (hm : StrictMono m) (he : Sublinear m (fun n => logErrorAt a (m n) (z n)))
    (hD : ∀ n, totalDegree (C (Q n)) ≤ D) (hn : ∀ n, Q n ≠ 0)
    (hh : ∀ i, Sublinear m (fun n => logHeight₁ (coordinates (C (Q n)) i))) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ᶠ n in atTop,
      MvPolynomial.eval (fun i => (z (t n) i : ℚ)) (Q (t n)) ≠ 0 := by
  obtain ⟨c,hc,u,r,hu,hr,ht⟩ := select_residue hm f.pos
  let w := z ∘ Function.invFun m
  have hw (n) : w (f.M*u n+c) = z (r n) := by
    rw [← congrFun ht n]
    exact congrArg z (Function.leftInverse_invFun hm.injective _)
  have herr := he.restrict hr
  change Sublinear (m ∘ r) (fun n => logErrorAt a ((m ∘ r) n) (z (r n))) at herr
  rw [ht] at herr
  let x (n : ℕ) (i : ↥(terms k D)) := algebraMap ℚ K (coordinates (C (Q (r n))) i.val)
  have hsmall (i : ↥(terms k D)) : Sublinear u (fun n => logHeight₁ (x n i)) := by
    have hr' := (hh i.val).restrict hr
    rw [ht] at hr'
    have hb := Small.rescale f.pos hu.tendsto_atTop (fun _ => Parameters.log_nonneg _) hr'
    exact ((hb.add hb).const_mul (Module.finrank ℚ K)).mono
      (fun _ => Parameters.log_nonneg _) (fun _ => rat_bound K _)
  obtain ⟨s,hs,L,_,ρ,hρ,hx⟩ := hcap c hc u w hu (by simp_rw [hw]; exact herr) _ x hsmall
  simp_rw [hw] at hρ
  obtain ⟨E,_,φ,hφ,F,hF⟩ := rational_model ρ (fun n => C (Q (r (s n))))
    (fun _ => hD _) (z ∘ (r ∘ s)) hρ hx
  exact ⟨r ∘ s,hr.comp hs,model_nonzero (Q := Q ∘ (r ∘ s)) hφ hF (fun _ => hn _)⟩

theorem rational_nonzeroAt {f : LocalFrame a K} (hcap : Captures f) : RationalNonzeroAt a := by
  by_contra h
  unfold RationalNonzeroAt at h
  push Not at h
  obtain ⟨D,_,h⟩ := h
  let P (j : ℕ) (x : ℕ × (Fin k → ℤ) × Params k ℚ) :=
    x.2.2.totalDegree ≤ D ∧ x.2.2 ≠ 0 ∧
    logErrorAt a x.1 x.2.1 + polyHeight (C x.2.2) ≤ (1 / ((j : ℝ)+1)) * x.1 ∧
    MvPolynomial.eval (fun i => (x.2.1 i : ℚ)) x.2.2 = 0
  have hh (j N : ℕ) : ∃ x, N < x.1 ∧ P j x := by
    obtain ⟨m,⟨z,Q,hd,hq,hc,hy⟩,hm⟩ :=
      ((h (1 / ((j : ℝ)+1)) (by positivity)).and_eventually (eventually_gt_atTop N)).exists
    exact ⟨(m,z,Q),hm,hd,hq,hc,hy⟩
  obtain ⟨x,hx,hx'⟩ := diagonal Prod.fst P hh
  let m j := (x j).1
  let z j := (x j).2.1
  let A j := (x j).2.2
  let Q (j : ℕ) := (pivot (C (A j)))⁻¹ • A j
  have he (j) : normalized (C (A j)) = C (Q j) := smul_C _ _
  have hn (j) : C (A j) ≠ 0 := C_ne_zero.mpr (hx' j).2.2.1
  have h₁ (j) := logErrorAt_nonneg a (m j) (z j)
  have h₂ (j) := polyHeight_nonneg (C (A j))
  have hc : Sublinear m (fun j => logErrorAt a (m j) (z j) + polyHeight (C (A j))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat ?_ ?_
    · exact fun j => div_nonneg (add_nonneg (h₁ j) (h₂ j)) (by positivity)
    · exact fun j => (div_le_iff₀ (by exact_mod_cast (hx' j).1 :
        (0 : ℝ) < (x j).1)).mpr (hx' j).2.2.2.1
  have hD (j) : totalDegree (C (Q j)) ≤ D := by
    rw [← he,normalized_degree (hn j),Bounds.degree_C]
    exact (hx' j).2.1
  have hQ (j) : Q j ≠ 0 := smul_ne_zero (inv_ne_zero (pivot_ne (hn j))) (hx' j).2.2.1
  have hp (i) : Sublinear m (fun j => logHeight₁ (coordinates (C (Q j)) i)) := by
    refine hc.mono (fun j => by positivity) (fun j => ?_)
    refine le_trans ?_ (le_add_of_nonneg_left (h₁ j))
    rw [← he]
    simpa [polyHeight,coordinates] using normalized_bound (hn j) i.1 i.2
  obtain ⟨t,_,ht⟩ := nonzero_subsequenceAt hcap hx
    (hc.mono h₁ (fun j => le_add_of_nonneg_right (h₂ j))) hD hQ hp
  obtain ⟨j,hj⟩ := ht.exists
  have hz : MvPolynomial.eval (fun i => (z (t j) i : ℚ)) (A (t j)) = 0 :=
    (hx' (t j)).2.2.2.2
  exact hj (by simp only [Q,MvPolynomial.smul_eq_C_mul,map_mul,hz,mul_zero])

/-- This bound involves the error and coefficient height alone. -/
theorem moving_boundAt (h : RationalNonzeroAt a) (B D : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ m : ℕ in atTop,
    ∀ (z : Fin k → ℤ) (K : Type) [Field K] [NumberField K] (A : Params k K),
      Module.finrank ℚ K ≤ B → A.totalDegree ≤ D → A ≠ 0 →
      logErrorAt a m z + polyHeight (C A) ≤ η*m →
        MvPolynomial.eval (fun i => (z i : K)) A ≠ 0 := by
  obtain ⟨D',hD',H,hH,ht⟩ := norm_bounds k B D
  obtain ⟨η,hη,hN⟩ := h D' hD'
  have hH' : 0 < H := by linarith
  refine ⟨η/2/H,by positivity,?_⟩
  filter_upwards [hN,eventual_linear_bound H (half_pos hη)] with m hm hlarge
  intro z K fld num A hb hd ha hc hz
  obtain ⟨Q,hq,hd',hh,hh'⟩ := ht K A hb hd ha
  apply hm z Q hd' hq _ (hh' z hz)
  have hu := mul_le_mul_of_nonneg_left hc hH'.le
  rw [← mul_assoc,mul_div_cancel₀ _ hH'.ne'] at hu
  have he := mul_le_mul_of_nonneg_right hH (logErrorAt_nonneg a m z)
  linarith

theorem moving_nonzeroAt (h : RationalNonzeroAt a) : MovingNonzeroAt a := by
  intro B D _ _
  obtain ⟨η,hη,hN⟩ := moving_boundAt h B D
  refine ⟨η,hη,?_⟩
  filter_upwards [hN] with m hm
  intro z K fld num A hb hd ha hc
  exact hm z K A hb hd ha ((le_add_of_nonneg_right (logDisc_nonneg K)).trans hc)

theorem nonzeroAt (f : LocalFrame a K) (hg : f.Good) : MovingNonzeroAt a :=
  moving_nonzeroAt (rational_nonzeroAt (captures f (Specialization.fixed K) hg))

end RPH.Factor
