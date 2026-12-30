module

public import RPH.LocalResidue
public import RPH.PointChart
public import RPH.CharacterChange

@[expose] public section


/-! A bad test at one residue captures the entire bounded window on that residue.
The multiplication of a torus point by a fixed character is absorbed over ℂ
before pulling back by a power. The actual points remain over the given field. -/
noncomputable section
open scoped Classical
open Multiplicative RPH.Survivors RPH.Coordinate
namespace RPH.Visits
variable {k p : ℕ} {K : Type} [Field K] [NumberField K] {a : ℕ → Fin k → ℝ}

theorem chart_add (b : Fin k → K) (M c t : ℕ) (v : Place K) (x : K) :
    chart b M (M*t+c) v x = x^t • chart b M c v x := by
  cases v with
  | inr _ => simp [chart]
  | inl σ =>
    funext i
    by_cases h : σ x = b i ^ M
    · simp only [chart,ite_eq_left h,Pi.smul_apply,smul_eq_mul,pow_add,pow_mul]
      rw [← h,map_mul,map_pow,σ.symm_apply_apply]
    · simp [chart,h]

variable (f : LocalFrame a K)

theorem translate (t : ℕ) {N : ℕ} (hN : 0 < N) :
    ∃ φ : F f.s ≃ₐ[ℂ] F f.s, ∀ u : Fin f.s → ℤ,
      φ (character N u) =
        algebraMap ℂ (F f.s) (f.incl (f.value u ^ t)) * character N u := by
  let w : Fin f.s → Fin f.s → ℤ := Pi.basisFun ℤ (Fin f.s)
  have hw : ⊤ ≤ Submodule.span ℤ (Set.range w) :=
    (Pi.basisFun ℤ (Fin f.s)).span_eq.ge
  have hb (i) : f.incl (f.value (w i) ^ t) ≠ 0 :=
    (map_ne_zero_iff _ f.incl.injective).mpr (pow_ne_zero _ (Units.ne_zero _))
  obtain ⟨φ,hφ⟩ := CharacterChange.translated_power w hw _ hb 1 N Nat.one_pos hN
  simp only [mul_one,one_smul] at hφ
  refine ⟨φ,fun u => ?_⟩
  have hu := hw (show u ∈ (⊤ : Submodule ℤ (Fin f.s → ℤ)) from trivial)
  simp only [CharacterChange.power N]
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    have he : character 1 (w i) = coord i := by
      rw [CharacterChange.expansion,Finset.prod_eq_single i]
      · simp [w,Pi.basisFun_apply]
      · intro j _ hj
        simp [w,Pi.basisFun_apply,Pi.single_eq_of_ne hj]
      · simp
    simpa only [CharacterChange.power N,he] using hφ i
  | zero => simp [CharacterChange.expansion,LocalFrame.value]
  | add x y _ _ hx hy =>
    simp only [CharacterChange.add,mul_pow,map_mul,hx,hy,LocalFrame.value,ofAdd_add,
      Units.val_mul] at *
    ring
  | smul n x _ hx =>
    rw [CharacterChange.scale,← zpow_natCast,← zpow_mul,mul_comm,
      zpow_mul,zpow_natCast,map_zpow₀,hx,mul_zpow]
    simp only [LocalFrame.value,ofAdd_zsmul,map_zpow,Units.val_zpow_eq_zpow_val,
      ← map_zpow₀]
    have eq (a : K) : (a ^ t) ^ n = (a ^ n) ^ t := by
      rw [← zpow_natCast,← zpow_natCast,← zpow_mul,← zpow_mul,mul_comm]
    rw [eq]

theorem pullback_bad (π : (Fin k → K) →ₗ[K] (Fin p → K)) {c N : ℕ}
    (hN : 0 < N) (h : ¬ RegularMap (f.pullback π c N)) (t : ℕ) :
    ¬ RegularMap (f.pullback π (f.M*t+c) N) := by
  obtain ⟨φ,hφ⟩ := translate f t hN
  have e : f.pullback π (f.M*t+c) N = φ ∘ f.pullback π c N := by
    funext i
    simp only [LocalFrame.pullback,Function.comp_apply,map_sum,LocalFrame.projected_add,Pi.smul_apply,
      smul_eq_mul,map_mul,AlgEquiv.commutes]
    apply Finset.sum_congr rfl
    intro u _
    change _ * character N u = _ * φ (character N u)
    rw [hφ]
    ring
  rw [e]
  intro hh
  apply h
  have he := regular φ.symm _ hh
  rwa [show φ.symm ∘ φ ∘ f.pullback π c N = f.pullback π c N from
    funext fun i => φ.symm_apply_apply _] at he

theorem finite_union {α : Type} {s : Set α} (hs : s.Finite) (T : α → Set (Fin k → ℤ))
    (ht : ∀ i ∈ s, PolyThin ℚ (T i)) : PolyThin ℚ (⋃ i ∈ s, T i) := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    simp only [Set.notMem_empty,Set.iUnion_of_empty,Set.iUnion_empty]
    exact .subset (.closed 1 one_ne_zero) (Set.empty_subset _)
  | @insert i s _ _ ih =>
    rw [Set.biUnion_insert]
    exact .union (ht i (Set.mem_insert ..)) (ih fun j hj => ht j (Set.mem_insert_of_mem _ hj))

theorem capture_block {c N : ℕ} (hN : 0 < N) {l : ℕ}
    (P : Projection.Split (f.W c) p l) (h : ¬ RegularMap (f.pullback P.π c N))
    {z : ℕ → Fin k → ℤ} (hz : BoundedRoundingAt a z) :
    PolyThin ℚ (Set.range (fun n => z (f.M*(n*N)+c))) := by
  apply PolyThin.subset (finite_union (f.finite_shifts P.π P.kernel hz)
    (f.imageSet P.π c N) (fun b _ => Pointwise.translated_thin f P b hN h))
  rintro _ ⟨n,rfl⟩
  exact Set.mem_iUnion₂.mpr ⟨_,Set.mem_range_self (n*N),f.progression_mem P.π c N z n⟩

theorem capture_one {c : ℕ} (h : ¬ f.GoodAt c)
    {z : ℕ → Fin k → ℤ} (hz : BoundedRoundingAt a z) :
    PolyThin ℚ (Set.range (fun n => z (f.M*n+c))) := by
  obtain ⟨p,l,_,_,⟨P⟩⟩ := LocalProjection.frame_coordinates f c
  rw [GeometricField.one_projectionAt f c P] at h
  unfold Geometric at h
  push Not at h
  obtain ⟨N,hN,h⟩ := h
  let T (t : ℕ) := Set.range (fun n => z (f.M*(n*N)+(f.M*t+c)))
  have ht (t : ℕ) : PolyThin ℚ (T t) := by
    let P' : Projection.Split (f.W (f.M*t+c)) p l :=
      { P with
        kernel := P.kernel.trans (LocalFrame.W_add f c t).symm
        restrict := by rw [LocalFrame.W_add]; exact P.restrict }
    exact capture_block f hN P' (pullback_bad f P.π hN h t) hz
  apply PolyThin.subset (finite_union (Set.finite_Iio N) T (fun t _ => ht t))
  rintro _ ⟨n,rfl⟩
  refine Set.mem_iUnion₂.mpr ⟨n%N,Nat.mod_lt n hN,n/N,?_⟩
  simp only [← add_assoc,← mul_add,Nat.div_add_mod' n N]

def window (a : ℕ → Fin k → ℝ) (m : ℕ) (C : ℝ) (x : Fin k → ℤ) : Prop :=
  ∀ i, |(x i : ℝ) - a m i| ≤ C

theorem capture {c : ℕ} (h : ¬ f.GoodAt c) (C : ℝ) :
    ∃ T, Covers.GeometricThin ℚ T ∧ ∀ m, m % f.M = c →
      ∀ x, window a m C x → Covers.coords ℚ x ∈ T := by
  obtain ⟨B,hB⟩ := boundedRoundingAt_floor a
  obtain ⟨d,hd⟩ := exists_int_gt (C+B)
  let S : Set (Fin k → ℤ) := Set.pi Set.univ (fun _ => Set.Icc (-d) d)
  have hs : S.Finite := Set.Finite.pi (fun _ => Set.finite_Icc _ _)
  let Z (v : Fin k → ℤ) := fun m => floorSeqAt a m + v
  have hz (v) : BoundedRoundingAt a (Z v) := by
    obtain ⟨D,hD⟩ := Finite.exists_le (fun i => |((v i : ℤ) : ℝ)|)
    refine ⟨B+D, fun m i => ?_⟩
    simp only [Z,Pi.add_apply,Int.cast_add,add_sub_right_comm]
    exact (abs_add_le ..).trans (add_le_add (hB m i) (hD i))
  let T (v : Fin k → ℤ) := Set.range (fun n => Z v (f.M*n+c))
  refine ⟨_, Covers.extension (finite_union hs T (fun v _ => capture_one f h (hz v))),
    fun m hm x hx => Set.mem_image_of_mem _ ?_⟩
  refine Set.mem_iUnion₂.mpr ⟨x - floorSeqAt a m, ?_,m / f.M,?_⟩
  · intro i _
    have he : |(x i : ℝ) - (floorSeqAt a m i : ℝ)| < d := by
      apply lt_of_le_of_lt _ hd
      exact (abs_sub_le _ (a m i) _).trans (add_le_add (hx i)
        (by rw [abs_sub_comm]; exact hB m i))
    rw [abs_lt] at he
    simp only [Pi.sub_apply,Set.mem_Icc]
    exact_mod_cast (show -(d : ℝ) ≤ (x i : ℝ) - (floorSeqAt a m i : ℝ) ∧
      (x i : ℝ) - (floorSeqAt a m i : ℝ) ≤ d from ⟨he.1.le,he.2.le⟩)
  · simp [Z,← hm,Nat.div_add_mod]

theorem capture_rounded {c : ℕ} (h : ¬ f.GoodAt c)
    {z : ℕ → Fin k → ℤ} (hz : BoundedRoundingAt a z) :
    ∃ T, Covers.GeometricThin ℚ T ∧ ∀ m, m % f.M = c → Covers.coords ℚ (z m) ∈ T := by
  obtain ⟨C,hC⟩ := hz
  obtain ⟨T,ht,he⟩ := capture f h C
  exact ⟨T,ht,fun m hm => he m hm _ (hC m)⟩

end RPH.Visits
