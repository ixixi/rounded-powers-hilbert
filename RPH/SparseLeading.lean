module

public import RPH.SparseBounds

@[expose] public section


/-! A largest coefficient outside the directions already killed gives strict contraction. -/
noncomputable section
open scoped Classical
open RPH.Laurent AddMonoidAlgebra Finset
namespace RPH.Sparse
variable {s d J : ℕ} {w : Exponent s 0 →+ ℤ} {q : Fin d → R s} {n : ℤ}

theorem bdd_dotQ (hb : ∀ j, Bdd w n (q j)) (v : Vec d) : Bdd w n (dotQ q v) := by
  apply Bdd.sum
  intro j _
  have hc : Bdd w 0 (algebraMap ℂ (R s) (v j)) := by
    intro x hx
    have he : x = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hx)
    rw [he,map_zero]
  simpa only [add_zero] using (hb j).mul hc

def side (q : Fin d → R s) (u : Fin s → ℤ) (m : Fin J → ℤ) (P : Fin J → Vec d) :=
  ∑ k, dotQ q (P k) * vecMon u (m k) (m k : ℂ)

def degreeSeq (N : ℕ) (k : Fin J) := ((N*(k.val+1) : ℕ) : ℤ)

theorem dot_column {I : Type} (U : I → Fin s → ℤ) (N : ℕ) (A B : Fin J → I → Vec d)
    (i : I) (q : Fin d → R s) :
    (∑ j, q j * V U N A B i j) =
      side q (U i) (degreeSeq N) (fun k => A k i) +
      side q (U i) (-degreeSeq N) (fun k => B k i) := by
  simp only [V,side,dotQ,degreeSeq,Pi.neg_apply,Int.cast_neg,Int.cast_natCast,
    mul_sum,mul_add,sum_mul,mul_assoc,vecMon_scale]
  rw [sum_comm,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rw [sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro j _
    rw [mul_comm _ (A k i j)]
  · apply sum_congr rfl
    intro j _
    rw [mul_comm _ (B k i j)]

theorem leading (W : Plane d) (P : Fin J → Vec d) (hp : ∃ k, P k ∉ W) :
    ∃ k, P k ∉ W ∧ ∀ l, k < l → P l ∈ W := by
  obtain ⟨j,hj⟩ := hp
  obtain ⟨k,hk,hm⟩ := exists_max_image (univ.filter (fun i => P i ∉ W)) id
    ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  exact ⟨k,(mem_filter.mp hk).2,fun i hi => by
    by_contra h
    exact (not_le_of_gt hi) (hm i (mem_filter.mpr ⟨mem_univ _,h⟩))⟩

theorem outside {I : Type} [Fintype I] (A B : Fin J → I → Vec d)
    (hf : rI (mixedV A B) univ = d) (W : Plane d) (hw : W ≠ ⊤) :
    ∃ i, (∃ k, A k i ∉ W) ∨ (∃ k, B k i ∉ W) := by
  by_contra! h
  have he : (⨆ i ∈ (univ : Finset I), mixedV A B i) ≤ W := by
    apply iSup₂_le
    intro i _
    apply Submodule.span_le.mpr
    rintro _ ⟨(k | k),rfl⟩
    · exact (h i).1 k
    · exact (h i).2 k
  have hl : d ≤ Module.finrank ℂ W := hf.ge.trans (Submodule.finrank_mono he)
  exact hw (Submodule.eq_top_of_finrank_eq <| le_antisymm W.finrank_le
    (by simpa [Vec,Module.finrank_pi] using hl))

theorem degreeSeq_pos {N : ℕ} (hn : 0 < N) (k : Fin J) : 0 < degreeSeq N k := by
  unfold degreeSeq
  positivity

theorem degreeSeq_strict {N : ℕ} (hn : 0 < N) : StrictMono (degreeSeq (J := J) N) := by
  intro a b h
  exact Int.ofNat_lt.mpr (Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ h) hn)

end RPH.Sparse
