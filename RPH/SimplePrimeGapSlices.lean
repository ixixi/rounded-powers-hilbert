module

public import RPH.SimplePrimeResidue
public import RPH.SimplePrimeGapInfinite
public import RPH.SimplePrimeGapRobust
public import RPH.GapObserve
public import RPH.GapRadius

@[expose] public section


/-! Fixed offsets on a residue of a Pisot or Salem base. -/
noncomputable section
open NumberField Filter RPH.Applications RPH.VojtaUse
open scoped Classical Topology
namespace RPH.SimplePrime.Gap

variable {K : Type} [Field K] [NumberField K] {β : ℝ} {x : K}
    (f : Frame (consecutive β 2) K) (he : f.incl x = (β : ℂ))
    (ht : Main.Pisot β ∨ Main.Salem β) (hrank : 2 < Main.threshold_rank β)

def offsets (β : ℝ) (x : K) (n : ℕ) : ℤ × ℤ := (b β x n, b β x (2*n))

def rate (s : K →ₐ[ℚ] ℂ) (x : K) (β : ℝ) (i : ℤ × ℤ) : ℝ :=
  slope s x β i.1 i.2

include he ht in
theorem offsets_finite : (Set.range (offsets β x)).Finite := by
  let _ := f.galois
  have hb := b_finite f.incl he ht
  exact (hb.prod hb).subset (by rintro _ ⟨n,rfl⟩; exact ⟨Set.mem_range_self _,Set.mem_range_self _⟩)

include he in
theorem offsets_pisot {c : ℕ} {i : ℤ × ℤ} {m : ℕ → ℕ} (hm : StrictMono m)
    (h : ∀ n, offsets β x (f.M*m n+c) = i) (hp : Main.Pisot β) :
    (i.1 = 0 ∨ i.1 = -1) ∧ (i.2 = 0 ∨ i.2 = -1) := by
  let _ := f.galois
  have hn : StrictMono (fun n => f.M*m n+c) :=
    fun _ _ h => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (hm h) f.pos) _
  have hn' : StrictMono (fun n => 2*(f.M*m n+c)) :=
    fun _ _ h => Nat.mul_lt_mul_of_pos_left (hn h) (by decide)
  have hb := b_pisot f.incl he hp
  obtain ⟨j,hj,hj'⟩ := ((hn.tendsto_atTop.eventually hb).and
    (hn'.tendsto_atTop.eventually hb)).exists
  rw [← h j]
  exact ⟨hj,hj'⟩

include he ht hrank in
theorem slice_total (hs : OAI.NumberTheory.Vojta.Setup) (hv : Truncated)
    (hr : LogForm.RegularFactorial) {w : Roots x → Fin f.s → ℤ}
    (hw : ∀ i, f.value (w i) = i.val ^ f.M)
    {c : ℕ} (hc : c < f.M) {i : ℤ × ℤ} {m : ℕ → ℕ} (hm : StrictMono m)
    (h : ∀ n, offsets β x (f.M*m n+c) = i) :
    let P := zeroSplit (W_bot f he ht c)
    let y n := gap β (f.M*m n+c)
    ∃ S : Finset (FinitePlace K), Weighted.Admissible f.localFrame S ∧
    (∀ᶠ n in atTop, y n ≠ 0) ∧
    let L := Weighted.total f.localFrame P S (H x w c i.1 i.2)
    Tendsto (fun n => logR1 (y n) / (m n : ℝ)) atTop (𝓝 L) ∧
    Tendsto (fun n => logsf (y n) / (m n : ℝ)) atTop (𝓝 L) ∧
    Tendsto (fun n => lograd (y n) / (m n : ℝ)) atTop (𝓝 L) := by
  intro P y
  have hpos : 0 < f.s := f.rank_pos (by decide)
    (fun j => one_lt_pow₀ (base_gt ht) (Nat.succ_ne_zero j.val))
  have hz : Sublinear (fun n => f.M*m n+c) (fun n => logError (consecutive β 2)
      (f.M*m n+c) (floorSeq (consecutive β 2) (f.M*m n+c))) := by
    simp only [Sublinear,logError_floor,zero_div]
    exact tendsto_const_nhds
  apply (prime_bound f.localFrame hs hv hr).eval_total hpos hc P
    (floorSeq (consecutive β 2)) hm hz _ (H_reduced f he ht hrank hw c i.1 i.2)
  exact observe_gap f.localFrame (lifted_int he ht) hw P _ m β
    (Eventually.of_forall fun n => congrArg Prod.fst (h n))
    (Eventually.of_forall fun n => congrArg Prod.snd (h n))

end RPH.SimplePrime.Gap
