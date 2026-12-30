module

public import RPH.SimplePrimeTotal

@[expose] public section


/-! Reassemble the finitely many trace errors. The subsequences may be
arbitrarily sparse, and their indices are measured before extraction. -/
noncomputable section
open Filter
open scoped Classical Topology
namespace RPH.SimplePrime

theorem finite_patch {ι : Type} {r : ℕ → ι} (hr : (Set.range r).Finite)
    {u : ℕ → ℝ}
    (h : ∀ i : ι, ∀ m : ℕ → ℕ, StrictMono m → (∀ n, r (m n) = i) →
      Sublinear m (fun n => u (m n))) : Sublinear id u := by
  by_contra hn
  obtain ⟨s,hs,hbad⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  have hb : ∃ᶠ n : ℕ in atTop, ∃ i ∈ Set.range r, r n = i ∧ u n / (n : ℝ) ∉ s :=
    hbad.mono fun n hn => ⟨r n,Set.mem_range_self _,rfl,hn⟩
  obtain ⟨i,_,hf⟩ := hr.frequently_exists.mp hb
  obtain ⟨m,hm,he⟩ := extraction_of_frequently_atTop hf
  obtain ⟨n,hn⟩ := ((h i m hm (fun n => (he n).1)).eventually
    (eventually_mem_set.mpr hs)).exists
  exact (he n).2 hn

theorem slope_error {m : ℕ → ℕ} (hm : StrictMono m) {M c : ℕ}
    {L : ℝ} {u : ℕ → ℝ}
    (h : Tendsto (fun n => u n / (m n : ℝ)) atTop (𝓝 (M*L))) :
    Sublinear m (fun n => u n - ((M*m n+c:ℕ):ℝ)*L) := by
  have hh := (h.sub_const (M*L)).sub (sublinear_const hm (c*L))
  rw [sub_self,sub_zero] at hh
  apply hh.congr'
  filter_upwards [hm.tendsto_atTop.eventually (eventually_gt_atTop 0)] with n hn
  have hp : (m n : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem residue_slope {ι : Type} {r : ℕ → ι} (hr : (Set.range r).Finite)
    (A : ι → ℝ) (u : ℕ → ℝ) {M : ℕ} (hM : 0 < M)
    (h : ∀ c < M, ∀ i : ι, ∀ m : ℕ → ℕ, StrictMono m →
      (∀ n, r (M*m n+c) = i) →
      Tendsto (fun n => u (M*m n+c) / (m n : ℝ)) atTop (𝓝 (M * A i))) :
    Sublinear id (fun n => u n - n * A (r n)) := by
  apply sublinear_residues hM
  intro c hc
  have hr' : (Set.range (fun n => r (M*n+c))).Finite :=
    hr.subset (by rintro y ⟨j,rfl⟩; exact Set.mem_range_self _)
  apply finite_patch hr'
  intro i m hm he
  simp only [he]
  exact slope_error (c := c) hm (h c hc i m hm he)

theorem positive_min {ι : Type} {r : ℕ → ι} (hr : (Set.range r).Finite)
    {A : ι → ℝ} (h : ∀ i, 0 < A i) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n*C ≤ n*A (r n) := by
  have hn : hr.toFinset.Nonempty :=
    ⟨r 0,hr.mem_toFinset.mpr (Set.mem_range_self _)⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image _ A hn
  exact ⟨A i,h i,fun n => mul_le_mul_of_nonneg_left
    (hi (r n) (hr.mem_toFinset.mpr (Set.mem_range_self _))) (Nat.cast_nonneg _)⟩

end RPH.SimplePrime
