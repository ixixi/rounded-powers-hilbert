module

public import RPH.SharpVolume
public import RPH.CenterRoots

@[expose] public section


/-! In a field of degree r, each pair of tuples forbids at most r−1
integral parameters on the curve of trace multipliers. -/
noncomputable section
open Polynomial Module Filter
open scoped Classical
namespace RPH.Conjugate
variable {k r : ℕ} {K L ι : Type} [Field K] [NumberField K] [Field L] [CharZero L]

theorem curve_degree (b : Basis (Fin r) ℚ K) (x : Emb K L → L) :
    (poly b x).natDegree ≤ r - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt i.isLt)

/-- The bound applies to all integer parameters, with no cutoff. -/
theorem pair_exclusions (b : Basis (Fin r) ℚ K) {x y : Emb K L → L} (h : x ≠ y) :
    let S := {t : ℤ | (poly b x).eval (t : L) = (poly b y).eval (t : L)}
    S.Finite ∧ S.ncard ≤ r - 1 := by
  let f : ℤ → L := Int.cast
  let T := (poly b x - poly b y).roots.toFinset
  have hi : Function.Injective f := Int.cast_injective
  have hm : ∀ t ∈ {t : ℤ | (poly b x).eval (t : L) = (poly b y).eval (t : L)},
      f t ∈ (T : Set L) := by
    intro t ht
    apply Multiset.mem_toFinset.mpr
    rw [mem_roots (sub_ne_zero.mpr ((poly_injective b).ne h)), IsRoot,
      eval_sub, sub_eq_zero]
    exact ht
  refine ⟨(T.finite_toSet.preimage hi.injOn).subset (fun t ht => hm t ht), ?_⟩
  refine (Set.ncard_le_ncard_of_injOn f hm hi.injOn T.finite_toSet).trans ?_
  rw [Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
    ((natDegree_sub_le ..).trans (max_le (curve_degree b x) (curve_degree b y))))

theorem separate_exact [Fintype ι] (b : Basis (Fin r) ℚ K)
    (x : ι → Emb K L → L) (hx : Function.Injective x) :
    ∃ t : ℕ, t ≤ Labels.bound (Fintype.card ι) (r-1) ∧
      Function.Injective (value (curve b t) ∘ x) := by
  have hi := (poly_injective b).comp hx
  obtain ⟨t,ht,h,_⟩ := Labels.separate_both hi hi
    (fun i => curve_degree b (x i)) (fun i => curve_degree b (x i))
  exact ⟨t,ht,by simpa only [Function.comp_def,poly,eval_finsetSum,eval_monomial,curve_value] using h⟩

theorem trace_model_exact {F : Family k K} (hm : F.Monic)
    (hn : ∀ y, ¬ (generic F).IsRoot y) (b : Basis (Fin (finrank ℚ K)) ℚ K) :
    ∃ t : ℕ, t ≤ Labels.bound (F.natDegree ^ finrank ℚ K) (finrank ℚ K) ∧
      ∃ Q : Family k ℚ, Model F (curve b t) Q := by
  obtain ⟨hc,hf⟩ := tuples_card hm (indets k K)
  let := Fintype.ofFinite (Tuples F (indets k K))
  obtain ⟨t,ht,hi⟩ := separate_exact b (fun x : Tuples F (indets k K) => x.val) Subtype.val_injective
  rw [Nat.card_eq_fintype_card] at hc
  have hpow := Nat.pow_le_pow_left hc 2
  have ht' : t ≤ Labels.bound (Fintype.card (Tuples F (indets k K))) (finrank ℚ K) :=
    ht.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  exact ⟨t,ht'.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hpow) (Nat.mul_le_mul_right _ hpow)),
    model_of_separated hm hn hi⟩

theorem root_exclusionAt_sharp {a : ℕ → Fin k → ℝ} (hq : RationalRootsAt a)
    (hb : ∀ B, 1 ≤ B → SmallBasis B)
    (hp : ∀ B D, 1 ≤ B → 1 ≤ D → ProductSize k B D) : RootExclusionAt a := by
  intro B D hB hD
  obtain ⟨A,hA,ha⟩ := hb B hB
  obtain ⟨H,hH,hc⟩ := curve_bound (k := k) B D
  obtain ⟨D',hD',C',hC,hs⟩ := hp B D hB hD
  obtain ⟨η,hη,hN⟩ := hq D' hD'
  have hA' : 0 < A := by linarith
  have hH' : 0 < H := by linarith
  have hC' : 0 < C' := by linarith
  let T : ℝ := C' * (H * A + 1)
  let U : ℝ := C' * (H * (A + B) + 1)
  have hT : 0 < T := by unfold T;positivity
  refine ⟨η/2/T,by positivity,?_⟩
  filter_upwards [hN,eventual_linear_bound U (half_pos hη)] with m hm hu
  intro z K fld num F hf hmon hn hcost y hy
  obtain ⟨b,hb'⟩ := ha K hf.1
  obtain ⟨t,ht,Q,hQ⟩ := trace_model_exact hmon hn b
  obtain ⟨hd,hh⟩ := hs K F _ Q hf hmon hQ
  have hr := hQ.2.2.2.1 z y hy
  apply hm z Q (positive hQ.1 hr) hd hQ.1 hQ.2.1 hQ.2.2.1 _ _ hr
  have ht' := hc K F b t _ hf (mul_nonneg hA'.le (add_nonneg (logDisc_nonneg K)
    zero_le_one)) hb' ht
  have h₁ := mul_le_mul_of_nonneg_left hcost hT.le
  rw [← mul_assoc,mul_div_cancel₀ _ hT.ne'] at h₁
  have h₂ := mul_le_mul_of_nonneg_left ht' hC'.le
  have h₃ := mul_le_mul_of_nonneg_right hC (logErrorAt_nonneg a m z)
  have h₄ := mul_nonneg (mul_nonneg hC'.le (mul_nonneg hH'.le hA'.le))
    (add_nonneg (polyHeight_nonneg F) (logErrorAt_nonneg a m z))
  have h₅ := mul_nonneg hC'.le (logDisc_nonneg K)
  unfold T U costAt at *
  linarith

theorem by_volume {a : ℕ → Fin k → ℝ} (h : RationalRootsAt a) :
    RootExclusionAt a :=
  root_exclusionAt_sharp h BasisVolume.small_basis_exact
    (fun B D _ _ => Trace.product_size k B D)

end RPH.Conjugate
