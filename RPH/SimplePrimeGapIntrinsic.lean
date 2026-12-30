module

public import RPH.SimplePrimeGapPowers
public import RPH.GapFieldTrace

@[expose] public section


/-! The two auxiliary trace sequences identify the finite correction
without choosing a preferred Galois overfield or invoking the height bound. -/
noncomputable section
open NumberField Filter RPH.Applications RPH.Weighted
open scoped Classical Topology
namespace RPH.SimplePrime.Gap
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
   {β : ℝ} {x : K} {y : L}

def testValue (x : K) (b₂ : ℤ) (n : ℕ) : ℤ :=
  tr x (2*n) + b₂ - tr x n ^ 2

theorem test_limit (f : Frame (consecutive β 2) K) (he : f.incl x = (β : ℂ))
    (hp : Main.Pisot β) (hr : 2 < Main.threshold_rank β) (b₂ : ℤ)
    (hb : b₂ = 0 ∨ b₂ = -1) (T : Finset ℕ)
    (had : Weighted.Admissible f.localFrame (above K T)) {m : ℕ → ℕ}
    (hm : StrictMono m) :
    Tendsto (fun n => untruncated T (testValue x b₂ (f.M*m n)) / ((f.M*m n : ℕ):ℝ))
      atTop (𝓝 (slope f.incl x β 0 b₂)) := by
  let _ := f.galois
  let _ : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have ht : Main.Pisot β ∨ Main.Salem β := Or.inl hp
  obtain ⟨w,hw,_⟩ := characters f he
  let P := zeroSplit (W_bot f he ht 0)
  let z := floorSeq (consecutive β 2)
  let G := H x w 0 0 b₂
  have hpos : 0 < f.s := f.rank_pos (by decide)
    (fun j => one_lt_pow₀ hp.1 (Nat.succ_ne_zero j.val))
  have hz : Sublinear (fun n => f.M*m n+0) (fun n => logError (consecutive β 2)
      (f.M*m n+0) (z (f.M*m n+0))) := by
    simp only [Sublinear,z,logError_floor,zero_div]
    exact tendsto_const_nhds
  let b n := testValue x b₂ (f.M*m n)
  have ho : GenericGerms.emit K (fun n => (b n : K)) =
      GenericLaurent.observe f.localFrame (constantGerm K) P z m G := by
    simpa only [G,b,testValue,add_zero] using! observe_H f.localFrame (lifted_int he ht)
      hw P z m 0 b₂
  have hg : G ≠ 0 := (H_reduced f he ht hr hw 0 0 b₂).ne_zero
  have hl (v : Moving.Place (above K T)) :=
    local_growth f.localFrame P (constantGerm K) z (fun _ => rfl) hm hz (small_fixed hm)
      hpos had v G hg _ ho
  have hn := (hl (.inl (Classical.arbitrary _))).1
  have hs : Tendsto (fun n => untruncated T (b n) / (m n : ℝ)) atTop
      (𝓝 (Weighted.total f.localFrame P (above K T) G)) := by
    apply (tendsto_finsetSum Finset.univ (fun v _ => (hl v).2)).congr'
    filter_upwards [hn] with n h
    rw [← Finset.sum_div,sum_of_logs _ (Int.cast_ne_zero.mp h)]
  have heq : Weighted.total f.localFrame P (above K T) G = f.M * slope f.incl x β 0 b₂ :=
    total_eq f.localFrame P he ht hr hw 0 b₂ (fun _ => ⟨Or.inl rfl,hb⟩)
    (above K T) had
  rw [heq] at hs
  have hc : (f.M:ℝ) ≠ 0 := by exact_mod_cast f.pos.ne'
  have hd := hs.div_const (f.M:ℝ)
  change Tendsto _ _ (𝓝 (((f.M:ℝ) * slope f.incl x β 0 b₂) / f.M)) at hd
  rw [mul_div_cancel_left₀ _ hc] at hd
  apply hd.congr'
  filter_upwards with n
  rw [Nat.cast_mul,mul_comm (f.M:ℝ),div_div]

theorem test_equal (f : Frame (consecutive β 2) K) (g : Frame (consecutive β 2) L)
    (he : f.incl x = (β : ℂ)) (hd : g.incl y = (β : ℂ)) (hp : Main.Pisot β)
    (hr : 2 < Main.threshold_rank β) (b₂ : ℤ) (hb : b₂ = 0 ∨ b₂ = -1) :
    slope f.incl x β 0 b₂ = slope g.incl y β 0 b₂ := by
  let _ := f.galois
  let _ := g.galois
  obtain ⟨U,hU⟩ := admissible_exists f.localFrame
  obtain ⟨V,hV⟩ := admissible_exists g.localFrame
  obtain ⟨T₁,h₁⟩ := above_superset U
  obtain ⟨T₂,h₂⟩ := above_superset V
  let T := T₁ ∪ T₂
  have hK : Weighted.Admissible f.localFrame (above K T) := by
    apply admissible_mono _ hU
    intro v hv
    obtain ⟨p,hp,hp',hv'⟩ := mem_above.mp (h₁ hv)
    exact mem_above.mpr ⟨p,Finset.mem_union_left _ hp,hp',hv'⟩
  have hL : Weighted.Admissible g.localFrame (above L T) := by
    apply admissible_mono _ hV
    intro v hv
    obtain ⟨p,hp,hp',hv'⟩ := mem_above.mp (h₂ hv)
    exact mem_above.mpr ⟨p,Finset.mem_union_right _ hp,hp',hv'⟩
  have ht (n : ℕ) : tr x n = tr y n := by
    have eq := (tr_trace f.incl he (lifted_int he (Or.inl hp)) n).trans
      (tr_trace g.incl hd (lifted_int hd (Or.inl hp)) n).symm
    exact_mod_cast eq
  have hf := test_limit f he hp hr b₂ hb T hK (m := fun n => g.M*n)
    (fun _ _ h => Nat.mul_lt_mul_of_pos_left h g.pos)
  have hg := test_limit g hd hp hr b₂ hb T hL (m := fun n => f.M*n)
    (fun _ _ h => Nat.mul_lt_mul_of_pos_left h f.pos)
  apply tendsto_nhds_unique hf
  apply hg.congr'
  filter_upwards with n
  rw [mul_left_comm g.M f.M n,testValue,testValue,ht,ht]

theorem correction_frame (f : Frame (consecutive β 2) K) (g : Frame (consecutive β 2) L)
    (he : f.incl x = (β : ℂ)) (hd : g.incl y = (β : ℂ)) (hp : Main.Pisot β)
    (hr : 2 < Main.threshold_rank β) :
    rho f.incl x = rho g.incl y ∧ delta x = delta y := by
  let _ := f.galois
  let _ := g.galois
  have hn : ¬ Main.Salem β := by
    intro hs
    have h := rho_lt he hp hr
    rw [rho_salem he hs hr] at h
    exact lt_irrefl _ h
  have hu := test_equal f g he hd hp hr (-1) (Or.inr rfl)
  have hz := test_equal f g he hd hp hr 0 (Or.inl rfl)
  simp [slope,hn] at hu hz
  have hβ := zero_lt_one.trans hp.1
  exact ⟨mul_left_cancel₀ hβ.ne' (Real.log_injOn_pos
    (mul_pos hβ (rho_pos he (Or.inl hp) hr))
    (mul_pos hβ (rho_pos hd (Or.inl hp) hr)) hu),by linarith⟩

theorem correction_intrinsic [IsGalois ℚ K] [IsGalois ℚ L]
    (s : K →ₐ[ℚ] ℂ) (t : L →ₐ[ℚ] ℂ)
    (he : s x = (β : ℂ)) (hd : t y = (β : ℂ)) (hp : Main.Pisot β)
    (hr : 2 < Main.threshold_rank β) :
    rho s x = rho t y ∧ delta x = delta y := by
  obtain ⟨f,hf,_,_⟩ := Frame.exists_with_lift s (consecutive β 2)
    (fun i => x ^ (i.val+1)) (fun i => by simp [he,consecutive])
    (fun _ => pow_ne_zero _ (lifted_ne he (Or.inl hp))) (by decide : 0 < 1)
  obtain ⟨g,hg,_,_⟩ := Frame.exists_with_lift t (consecutive β 2)
    (fun i => y ^ (i.val+1)) (fun i => by simp [hd,consecutive])
    (fun _ => pow_ne_zero _ (lifted_ne hd (Or.inl hp))) (by decide : 0 < 1)
  rw [← hf] at he ⊢
  rw [← hg] at hd ⊢
  exact correction_frame f g he hd hp hr

end RPH.SimplePrime.Gap
