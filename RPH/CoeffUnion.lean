module

public import RPH.LocalResult

@[expose] public section


/-! A finite list of Laurent models, one for each residue. The input
requires no coefficients at later origins and no uniform error bound
across the list. The field is fixed, but even the ranks may vary. -/
noncomputable section
open scoped Classical
open RPH.Covers RPH.Series RPH.VojtaUse
namespace RPH
variable {k M : ℕ} {K : Type} [Field K] [NumberField K]
  {a : ℕ → Fin k → ℝ}

namespace LocalInput

/-- Starting at M*t+c uses origin t in the period-one model. -/
theorem shifted (P : LocalInput k K) {c : ℕ}
    (h : BoundedDiff (fun n => a (M*n+c)) P.center) (t : ℕ) :
    BoundedDiff (fun n => a (M*n+(M*t+c))) (fun n => P.center (n+t)) ∧
    P.frame.W t = P.W ∧
    ∀ v u, P.frame.coeff t v (P.value u) = P.value u ^ t • P.p v u := by
  obtain ⟨C,hC⟩ := h
  refine ⟨⟨C,fun n i => ?_⟩,?_,fun v u => ?_⟩
  · simpa only [Nat.mul_add,Nat.add_assoc] using hC (n+t) i
  · simpa only [show P.frame.M = 1 from rfl,one_mul,add_zero] using
      (P.frame.W_add 0 t).trans P.frame_W
  · simpa only [show P.frame.M = 1 from rfl,one_mul,add_zero,P.frame_coeff] using
      P.frame.coeff_add 0 t v (P.value u)

variable (P : Fin M → LocalInput k K) (hM : 0 < M)

/-- The test uses only the supplied representative. -/
def passes (m : ℕ) : Prop :=
  (P ⟨m % M, Nat.mod_lt m hM⟩).frame.GoodAt 0

theorem passes_mod (m : ℕ) : passes P hM (m % M) = passes P hM m :=
  congrArg (fun c : Fin M => (P c).frame.GoodAt 0)
    (Fin.ext (Nat.mod_mod m M) : (⟨(m%M)%M,Nat.mod_lt _ hM⟩ : Fin M) =
      ⟨m%M,Nat.mod_lt _ hM⟩)

theorem passes_shift (c : Fin M) (t : ℕ) :
    passes P hM (M*t+c.val) ↔ (P c).frame.GoodAt 0 := by
  have he : (⟨(M*t+c.val)%M,Nat.mod_lt _ hM⟩ : Fin M) = c := by
    apply Fin.ext
    change (M*t+c.val)%M = c.val
    rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt c.isLt]
  unfold passes
  rw [he]

variable (ha : ∀ c : Fin M, BoundedDiff (fun n => a (M*n+c.val)) (P c).center)
include ha hM

/-- Choose the thin set before the time, the rounded point, or a
rounding rule. The empty family of failures is included. -/
theorem failed_windows (C : ℝ) :
    ∃ T, GeometricThin ℚ T ∧ ∀ m, ¬ passes P hM m →
      ∀ x, Visits.window a m C x → coords ℚ x ∈ T := by
  let S := Finset.univ.filter (fun c : Fin M => ¬ (P c).frame.GoodAt 0)
  have collect (F : Finset (Fin M)) (hF : F ⊆ S) :
      ∃ T, GeometricThin ℚ T ∧ ∀ c ∈ F, ∀ m, m % M = c.val →
        ∀ x, Visits.window a m C x → coords ℚ x ∈ T := by
    induction F using Finset.induction_on with
    | empty => exact ⟨_,extension (PolyThin.closed 1 one_ne_zero),by simp⟩
    | @insert c F _ ih =>
      have hf := (Finset.mem_filter.mp (hF (Finset.mem_insert_self c F))).2
      obtain ⟨T,ht,hT⟩ := (P c).bad_window (ha c) hf C
      obtain ⟨U,hu,hU⟩ := ih (fun _ hi => hF (Finset.mem_insert_of_mem hi))
      refine ⟨_,ht.union hu,fun j hj m hm x hx => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Or.inl (hT m hm x hx)
      · exact Or.inr (hU _ hj m hm x hx)
  obtain ⟨T,ht,hT⟩ := collect S (Finset.Subset.refl _)
  exact ⟨T,ht,fun m hn => hT ⟨m%M,Nat.mod_lt _ hM⟩
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩) m rfl⟩

end LocalInput

namespace Main
open LocalInput

variable (hp : BranchPurity) (hc : Splitting.Comparison)
  (hs : OAI.NumberTheory.Vojta.Setup) (hv : Truncated) (hr : LogForm.RegularFactorial)
  (P : Fin M → LocalInput k K) (hM : 0 < M)
  (ha : ∀ c : Fin M, BoundedDiff (fun n => a (M*n+c.val)) (P c).center)
include hp hc hs hv hr ha hM

/-- Common specialization budget for all passing residues, one thin
set for the remaining windows, and the criterion for any rounding. -/
theorem laurent_result :
    (∀ c : Fin M, (P c).frame.GoodAt 0 ↔ UniformOn a {m | m % M = c.val}) ∧
    UniformOn a {m | passes P hM m} ∧
    (∀ C : ℝ, ∃ T, GeometricThin ℚ T ∧ ∀ m, ¬ passes P hM m →
      ∀ x, Visits.window a m C x → coords ℚ x ∈ T) ∧
    ∀ z, BoundedRoundingAt a z →
      ((∀ c, (P c).frame.GoodAt 0) ↔ UH ℚ z) ∧
      (UH ℚ z ↔ AllUH z) ∧ (AllUH z ↔ UniformAt a) ∧
        Visits.Maximum z (Visits.rate M (passes P hM)) := by
  have per (c : Fin M) := laurent_progression hp hc hs hv hr (P c) c.isLt (ha c)
  have hu : UniformOn a {m | passes P hM m} := by
    let S := Finset.univ.filter fun c : Fin M => (P c).frame.GoodAt 0
    apply (UniformOn.finite_union S (fun c => {m | m % M = c.val}) (a := a)
      (fun c h => (per c).mp (Finset.mem_filter.mp h).2)).of_subset
    intro m h
    exact Set.mem_iUnion₂.mpr ⟨⟨m%M,Nat.mod_lt _ hM⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
  have hw := failed_windows P hM ha
  refine ⟨per,hu,hw,fun z hz => ?_⟩
  have nec (h : UH ℚ z) (c : Fin M) : (P c).frame.GoodAt 0 := by
    let e (n : ℕ) := M*n+c.val
    have he : Function.Injective e := by
      intro n t hnt
      exact Nat.eq_of_mul_eq_mul_left hM (Nat.add_right_cancel hnt)
    have hz' : BoundedRoundingAt (a ∘ e) (z ∘ e) := by
      obtain ⟨C,hC⟩ := hz
      exact ⟨C,fun n => hC (e n)⟩
    have h' : UH ℚ (z ∘ e) := fun T ht => (h T ht).preimage (f := e) he.injOn
    have u := (bounded_result (P c).frame hp hc hs hv hr (ha c)).2.2.2 (z ∘ e) hz'
    exact (P c).frame_good.mp (u.1.mpr h')
  have suff (g : ∀ c, (P c).frame.GoodAt 0) : UniformAt a :=
    uniformOn_univ.mp (hu.of_subset fun _ _ => g _)
  have u (h : UH ℚ z) := suff (nec h)
  refine ⟨⟨fun g => (suff g).avoid hz ℚ,nec⟩,
    ⟨fun h => (u h).avoid hz,fun h => h ℚ⟩,
    ⟨fun h => u (h ℚ),fun h => h.avoid hz⟩,?_⟩
  obtain ⟨C,hC⟩ := hz
  obtain ⟨T,ht,hT⟩ := hw C
  apply Visits.maximum hM
  · simp only [passes_mod]
    exact hu.avoid ⟨C,hC⟩
  · intro c _ hn
    refine ⟨T,ht,fun m hm => hT m ?_ _ (hC m)⟩
    rwa [← passes_mod P hM m,hm]

end Main
end RPH
