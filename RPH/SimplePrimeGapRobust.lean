module

public import RPH.SimplePrimeGapReduced
public import RPH.RobustConjugates
public import RPH.GapProjection
public import RPH.SparseVisits

@[expose] public section


/-! Logarithmic rank of the original consecutive-power rows, in the
projection onto the coordinates surviving a first exceptional exponent. -/

noncomputable section
open RPH.Edge RPH.Survivors
open scoped Classical
namespace RPH.SimplePrime.Gap

variable {K : Type} [Field K] [NumberField K] {x : K} {X : ℝ} {k d l c h u : ℕ}

def column (d : ℕ) (x : K) (c : ℕ) (j i : Fin d) : K :=
  if i = j then (x ^ c) ^ (j.val+1) else 0

theorem column_fixed (c : ℕ) (j : Fin d) (σ μ : K ≃ₐ[ℚ] K) (he : σ x = μ x) :
    σ ∘ column d x c j = μ ∘ column d x c j := by
  funext i
  by_cases h : i = j <;> simp [column,h,he]

theorem column_span (d : ℕ) (ι : K →ₐ[ℚ] ℂ) (hx : 1 < ‖ι x‖) (c : ℕ) :
    Submodule.span ℂ (Set.range fun p : (K ≃ₐ[ℚ] K) × Fin d =>
      ι ∘ p.1 ∘ column d x c p.2) = ⊤ := by
  let U := Submodule.span ℂ (Set.range fun p : (K ≃ₐ[ℚ] K) × Fin d =>
      ι ∘ p.1 ∘ column d x c p.2)
  have hn : ι x ≠ 0 := by
    intro h
    simp [h] at hx
    exact hx.not_ge zero_le_one
  have he (j : Fin d) : (Pi.single j 1 : Fin d → ℂ) ∈ U := by
    have hv : ((ι x ^ c) ^ (j.val+1)) • (Pi.single j 1 : Fin d → ℂ) ∈ U := by
      apply Submodule.subset_span
      refine ⟨(AlgEquiv.refl,j),?_⟩
      funext i
      by_cases h : i = j <;> simp [column,h]
    have ht := U.smul_mem (((ι x ^ c) ^ (j.val+1))⁻¹) hv
    rwa [inv_smul_smul₀ (pow_ne_zero _ (pow_ne_zero _ hn))] at ht
  apply top_unique
  intro y _
  change y ∈ U
  rw [← Projection.sum_std y]
  exact U.sum_mem fun j _ => U.smul_mem _ (he j)

theorem trace_family (f : Frame (consecutive X k) K) (w : Roots x → Fin f.s → ℤ)
    (τ : Roots x → (K ≃ₐ[ℚ] K)) (hτ : ∀ i, τ i x = i.val) (r u : ℕ) :
    sums d (scaled f w r u 1) =
      Coeff.family w (fun j i => f.incl ∘ τ i ∘ column d x r j) u := by
  funext j
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single j]
  · simp only [Function.comp_apply,column,ite_true,scaled,
      map_pow,hτ,mul_pow,character_nsmul,pow_mul]
  · intro a _ ha
    simp [column,Ne.symm ha]
  · simp

open RPH.Sparse RPH.Coordinate RPH.CharacterChange in
theorem rows_power {a : ℕ → Fin k → ℝ} {I : Type} [Fintype I]
    (f : LocalFrame a K) (P : Projection.Split (f.W c) d l)
    (w : I → Fin f.s → ℤ) (A : Fin d → I → Fin d → ℂ)
    (he : f.pullback P.π c 1 = Coeff.family w A u) :
    rows f P = splitRows w u A 0 := by
  have hi : Function.Injective (fieldMap f.s) :=
    (FreeClosure.emb_inj _).comp (torusEquiv f.s).injective
  funext j
  exact hi (congrFun ((row_image f P).trans (he.trans (image_split w A u).symm)) j)

theorem consecutive_robust (f : Frame (consecutive X k) K)
    (he : f.incl x = (X : ℂ)) (hx : 1 < X) (hk : 0 < k) (hm : Coeff.First X h)
    (hd : h ∣ f.M) (hu : 0 < u) (hu' : u = h / h.gcd c)
    (hrank : k / u < Main.threshold_rank (X^h))
    (P : Projection.Split (f.localFrame.W c) (k/u) l) (hP : P.π = pick k hu) :
    RowsRobust f.localFrame P := by
  let _ := f.galois
  have hh := Coeff.first_collapse he hx hm
  have he' := lift_pow he h
  have hi := (lift_integral he').mpr (hm.1.2.elim (·.2.1) (·.2.1))
  have hi' := IsIntegral.of_pow hm.1.1 hi
  have hs := f.rank_link hx hk he hi' (hh ▸ hm.1.1) (hh ▸ hd)
  rw [← hh] at hs
  rw [← Sparse.threshold_eq he hx hm,← hs] at hrank
  obtain ⟨r,w,_,hw,hf,_⟩ := survivors f hx hk he hi' hh hd hu hu'
  choose τ hτ using conjugate (x^h)
  have hx' := lift_norm he' (one_lt_pow₀ hx hm.1.1.ne')
  have hp : f.localFrame.pullback P.π c 1 =
      Coeff.family w (fun j i => f.incl ∘ τ i ∘ column (k/u) (x^h) r j) u := by
    rw [hP,f.localFrame_pullback,hf 1]
    exact trace_family f w τ (fun i => (hτ i).symm) r u
  rw [RowsRobust,rows_power _ _ _ _ hp]
  exact Coeff.robust_standard f.incl hx' hi (small f.incl he' hm.1.2) hs w hw τ
    (fun i => (hτ i).symm) (column (k/u) (x^h) r) (column_fixed r)
    (column_span _ f.incl hx' r) hrank u hu

theorem rows_robust (f : Frame (consecutive X 2) K)
    (he : f.incl x = (X : ℂ)) (hx : 1 < X) (hm : Coeff.First X h)
    (hd : h ∣ f.M) (hrank : 2 < Main.threshold_rank (X^h))
    (hu : 0 < u) (hu' : u = h / h.gcd c)
    (P : Projection.Split (f.localFrame.W c) (2/u) l) (hP : P.π = pick 2 hu) :
    RowsRobust f.localFrame P :=
  consecutive_robust f he hx (by decide) hm hd hu hu'
    (lt_of_le_of_lt (Nat.div_le_self _ _) hrank) P hP

theorem H_reduced (f : Frame (consecutive X 2) K) (he : f.incl x = (X : ℂ))
    (ht : Main.Pisot X ∨ Main.Salem X) (hrank : 2 < Main.threshold_rank X)
    {w : Roots x → Fin f.s → ℤ} (hw : ∀ i, f.value (w i) = i.val ^ f.M)
    (c : ℕ) (b₁ b₂ : ℤ) : Squarefree (H x w c b₁ b₂) := by
  have hm : Coeff.First X 1 := ⟨⟨Nat.one_pos,by simpa using ht⟩,fun _ hi => hi.1⟩
  have hid : pick (K := K) 2 (by decide : 0 < 1) = LinearMap.id := by
    apply LinearMap.ext
    intro y
    funext i
    change y (index 2 (by decide : 0 < 1) i) = y i
    congr 1
    apply Fin.ext
    simp [index]
  have hr := rows_robust f he (ht.elim (·.1) (·.1)) hm (one_dvd f.M)
    (by simpa using hrank) (by decide : 0 < 1) (c := c) (by simp)
    (zeroSplit (W_bot f he ht c)) hid.symm
  exact H_squarefree f (W_bot f he ht c) hr x w (projected f he ht hw c) b₁ b₂

end RPH.SimplePrime.Gap
