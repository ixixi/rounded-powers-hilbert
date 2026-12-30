module

public import RPH.Center

@[expose] public section


/-! Bounded perturbations of the centre and finite unions of time sets. -/
noncomputable section
open scoped Classical
namespace RPH
variable {k : ℕ} {a b d : ℕ → Fin k → ℝ} {z : ℕ → Fin k → ℤ} {S T : Set ℕ}

theorem BoundedDiff.symm (h : BoundedDiff a b) : BoundedDiff b a := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C,fun m i => (abs_sub_comm _ _).trans_le (hC m i)⟩

theorem BoundedDiff.trans (h : BoundedDiff a b) (h' : BoundedDiff b d) : BoundedDiff a d := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := h'
  exact ⟨C+D,fun m i => (abs_sub_le _ _ _).trans (add_le_add (hC m i) (hD m i))⟩

theorem BoundedDiff.boundedRoundingAt_iff (h : BoundedDiff a b) :
    BoundedRoundingAt a z ↔ BoundedRoundingAt b z := by
  change BoundedDiff (fun m i => (z m i : ℝ)) a ↔ BoundedDiff (fun m i => (z m i : ℝ)) b
  exact ⟨fun e => e.trans h,fun e => e.trans h.symm⟩

theorem BoundedDiff.log_le (h : BoundedDiff a b) :
    ∃ C : ℝ, ∀ m z, logErrorAt a m z ≤ logErrorAt b m z + C := by
  obtain ⟨C,hC⟩ := h.symm
  let A := 1 + |C|
  have ha : 1 ≤ A := le_add_of_nonneg_right (abs_nonneg _)
  refine ⟨Real.log A,fun m z => ?_⟩
  have he := one_le_errorSizeAt b m z
  rw [logErrorAt,logErrorAt,← Real.log_mul (zero_lt_one.trans_le he).ne'
    (zero_lt_one.trans_le ha).ne']
  refine Real.log_le_log (zero_lt_one.trans_le (one_le_errorSizeAt _ _ _)) ?_
  apply Finset.sup'_le
  rintro (_|i) _
  · exact one_le_mul_of_one_le_of_one_le he ha
  · change |(z i : ℝ) - a m i| ≤ _
    unfold A
    rw [mul_add,mul_one]
    exact (abs_sub_le _ (b m i) _).trans (add_le_add (abs_le_errorSizeAt _ _ _ i)
      ((hC m i).trans ((le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) he))))

theorem UniformAt.onSet (h : UniformAt a) (T : Set ℕ) : UniformOn a T := by
  intro B D hB hD
  obtain ⟨η,hη,r,hr,H⟩ := h B D hB hD
  exact ⟨η,hη,r,hr,fun m hm _ => H m hm⟩

theorem uniformOn_univ : UniformOn a Set.univ ↔ UniformAt a := by
  refine ⟨fun h B D hB hD => ?_,fun h => h.onSet _⟩
  obtain ⟨η,hη,r,hr,H⟩ := h B D hB hD
  exact ⟨η,hη,r,hr,fun m hm => H m hm trivial⟩

theorem UniformOn.of_subset (h : UniformOn a T) (hst : S ⊆ T) : UniformOn a S := by
  intro B D hB hD
  obtain ⟨η,hη,r,hr,H⟩ := h B D hB hD
  exact ⟨η,hη,r,hr,fun m hm hs => H m hm (hst hs)⟩

theorem UniformOn.union (hs : UniformOn a S) (ht : UniformOn a T) :
    UniformOn a (S ∪ T) := by
  intro B D hB hD
  obtain ⟨η,hη,r,hr,H⟩ := hs B D hB hD
  obtain ⟨θ,hθ,t,ht',G⟩ := ht B D hB hD
  refine ⟨min η θ,lt_min hη hθ,max r t,hr.trans (le_max_left ..),?_⟩
  intro m hm hst z K _ _ F hF h
  rcases hst with h₁|h₂
  · exact H m ((le_max_left ..).trans hm) h₁ z K F hF
      (h.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _)))
  exact G m ((le_max_right ..).trans hm) h₂ z K F hF
    (h.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg _)))

theorem UniformOn.finite_union {I : Type} (s : Finset I) (P : I → Set ℕ)
    (h : ∀ i ∈ s, UniformOn a (P i)) : UniformOn a (⋃ i ∈ s, P i) := by
  induction s using Finset.induction_on with
  | empty =>
    intro B D _ _
    refine ⟨1,one_pos,1,le_rfl,?_⟩
    intro m hm hs
    simp at hs
  | @insert i s hi ih =>
    rw [Finset.set_biUnion_insert]
    exact (h i (Finset.mem_insert_self ..)).union (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem UniformOn.perturb (u : UniformOn a S) (h : BoundedDiff a b) : UniformOn b S := by
  obtain ⟨C,hC⟩ := h.log_le
  intro B D hB hD
  obtain ⟨η,hη,r,hr,H⟩ := u B D hB hD
  obtain ⟨t,ht⟩ := exists_nat_gt (C / (η/2))
  refine ⟨η/2,by positivity,max r t,hr.trans (le_max_left ..),?_⟩
  intro m hm hs z K _ _ F hF h
  apply H m ((le_max_left ..).trans hm) hs z K F hF
  have hle : C / (η/2) ≤ m :=
    ht.le.trans (Nat.cast_le.mpr ((le_max_right ..).trans hm))
  have hh := (div_le_iff₀ (by positivity : 0 < η/2)).mp hle
  unfold costAt at h ⊢
  linarith [hC m z]

theorem BoundedDiff.uniformOn_iff (h : BoundedDiff a b) :
    UniformOn a S ↔ UniformOn b S :=
  ⟨fun u => u.perturb h,fun u => u.perturb h.symm⟩

theorem BoundedDiff.uniformAt_iff (h : BoundedDiff a b) :
    UniformAt a ↔ UniformAt b := by
  rw [← uniformOn_univ,← uniformOn_univ]
  exact h.uniformOn_iff

theorem uniformOn_of_refinement {M h c : ℕ} (hM : 0 < M) (hd : h ∣ M)
    (hgood : ∀ j < M, j % h = c → UniformOn a {m | m % M = j}) :
    UniformOn a {m | m % h = c} := by
  let F := (Finset.range M).filter (fun j => j % h = c)
  have H := UniformOn.finite_union F (fun j => {m | m % M = j}) (a := a)
    (fun j hj => hgood j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
      (Finset.mem_filter.mp hj).2)
  apply H.of_subset
  intro m hm
  exact Set.mem_iUnion₂.mpr ⟨m % M,Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.mod_lt _ hM),(Nat.mod_mod_of_dvd m hd).trans hm⟩,rfl⟩

end RPH
namespace RPH
variable {k : ℕ}

theorem uniformAt_progression (a : ℕ → Fin k → ℝ) {M c : ℕ} (hc : c < M) :
    UniformAt (fun n => a (M*n+c)) ↔ UniformOn a {m | m % M = c} := by
  have hM : 0 < M := Nat.zero_le c |>.trans_lt hc
  constructor
  · intro h B D hB hD
    obtain ⟨η,hη,r,hr,H⟩ := h B D hB hD
    have hp : 0 < (M:ℝ) + c := by positivity
    refine ⟨η / (M+c),by positivity,M*r+c,
      (Nat.mul_pos hM hr).trans_le (Nat.le_add_right _ _),?_⟩
    intro m hm hs z K _ _ F hF h
    have he : m = M*(m/M)+c := by
      change m % M = c at hs
      rw [← hs,Nat.div_add_mod]
    let n := m/M
    have hn : r ≤ n := by
      have hle : M*r ≤ M*n := Nat.le_of_add_le_add_right (hm.trans_eq he)
      exact Nat.le_of_mul_le_mul_left hle hM
    apply H n hn z K F hF
    have hw : (m:ℝ) ≤ (M+c : ℝ) * n := by
      have e : m ≤ (M+c)*n := by
        rw [Nat.add_mul]
        exact he.le.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right c (hr.trans hn)) _)
      exact_mod_cast e
    have hb := (h.trans (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ η / (M+c))))
    rw [← mul_assoc,div_mul_cancel₀ _ hp.ne'] at hb
    change costAt a (M*n+c) z F ≤ _
    rw [← show m = M*n+c from he]
    exact hb
  intro h B D hB hD
  obtain ⟨η,hη,r,hr,H⟩ := h B D hB hD
  refine ⟨η,hη,r,hr,?_⟩
  intro n hn z K _ _ F hF h
  have hle : n ≤ M*n+c := (Nat.le_mul_of_pos_left n hM).trans (Nat.le_add_right _ _)
  apply H _ (hn.trans hle) _ z K F hF
  · exact h.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) hη.le)
  · change (M*n+c)%M = c
    rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]

end RPH
