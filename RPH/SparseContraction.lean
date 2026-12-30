module

public import RPH.SparseLeading

@[expose] public section


/-! Strict improvement in the selected weight for the derivative in the leading direction. -/
noncomputable section
open scoped Classical
open RPH.Laurent AddMonoidAlgebra Finset
namespace RPH.Sparse
variable {s d J N : ℕ} {w : Exponent s 0 →+ ℤ} {q : Fin d → R s} {n : ℤ}

theorem drop_side (u : Fin s → ℤ) (m : Fin J → ℤ) (P Q : Fin J → Vec d)
    (W : Plane d) (he : annihilates q W) (k : Fin J) (hk : ∀ l, k < l → P l ∈ W)
    {t : ℤ} (ha : Along w u t) (hp : ∀ i, 0 < t * m i)
    (hs : StrictMono (fun i => t * m i)) (hb : ∀ j, Bdd w n (q j))
    (hc : Bdd w n (side q u m P + side q u (-m) Q)) :
    Bdd w (n-1) (dotQ q (P k)) := by
  have hkp := hp k
  have hq : Bdd w n (side q u (-m) Q) := by
    apply Bdd.sum
    intro i _
    apply ((bdd_dotQ hb _).mul (ha.bdd _ _)).mono_bound
    rw [Pi.neg_apply,mul_neg]
    have := hp i
    omega
  let z := (univ.erase k).sum (fun l => dotQ q (P l) * vecMon u (m l) (m l : ℂ))
  have hz : Bdd w (n+t*m k-1) z := by
    apply Bdd.sum
    intro i hi
    rcases lt_or_gt_of_ne (mem_erase.mp hi).1 with h | h
    · apply ((bdd_dotQ hb _).mul (ha.bdd _ _)).mono_bound
      have hl : t * m i < t * m k := hs h
      omega
    · rw [he _ (hk i h),zero_mul]
      exact Bdd.zero _ _
  have ht : Bdd w (n+t*m k-1) (dotQ q (P k) * vecMon u (m k) (m k : ℂ)) := by
    have hv : Bdd w n (side q u m P) := by simpa only [add_sub_cancel_right] using hc.sub hq
    have hsub := (hv.mono_bound (show n ≤ n + t * m k - 1 by omega)).sub hz
    unfold side at hsub
    rw [← add_sum_erase _ _ (mem_univ k),add_sub_cancel_right] at hsub
    exact hsub
  have hm : m k ≠ 0 := right_ne_zero_of_mul hkp.ne'
  obtain ⟨x,hx,hw⟩ := ha.cap (m k) (m k : ℂ) (by exact_mod_cast hm)
  intro y hy
  have hl := (product_support_iff w _ _ _).mp ht y hy x hx
  rw [hw] at hl
  omega

variable {D : Fin d → Fin s → R s} {I : Type} {U : I → Fin s → ℤ}
variable {A B : Fin J → I → Vec d} {a : I} {C : Fin d → R s}

theorem contract_pos (hn : 0 < N) (W : Plane d) (ha : Along w (U a) 1)
    (hb : Bounds D (V U N A B a) w) (hb' : Bounds D C (-w))
    (ho : ∃ k, A k a ∉ W) :
    ∃ v : Vec d, v ∉ W ∧ Contracts D W v w := by
  obtain ⟨k,hk,hl⟩ := leading W (fun k => A k a) ho
  refine ⟨_,hk,?_⟩
  intro h q H he l n hd hu
  obtain ⟨hq,hc⟩ := hb H n hu
  rw [dot_column] at hc
  exact ⟨bdd_dotQ (hb' H l hd).1 _,drop_side _ _ (fun k => A k a) _ W he k hl ha
    (fun i => by simpa using degreeSeq_pos hn i) (by simpa using
    (degreeSeq_strict (J := J) hn)) hq hc⟩

theorem contract_neg (hn : 0 < N) (W : Plane d) (ha : Along w (U a) (-1))
    (hb : Bounds D (V U N A B a) w) (hb' : Bounds D C (-w))
    (ho : ∃ k, B k a ∉ W) :
    ∃ v : Vec d, v ∉ W ∧ Contracts D W v w := by
  obtain ⟨k,hk,hl⟩ := leading W (fun k => B k a) ho
  refine ⟨_,hk,?_⟩
  intro h q H he l n hd hu
  obtain ⟨hq,hc⟩ := hb H n hu
  rw [dot_column,add_comm] at hc
  refine ⟨bdd_dotQ (hb' H l hd).1 _,drop_side _ (-degreeSeq N) (fun k => B k a)
    (fun k => A k a) W he k hl ha ?_ ?_ hq ?_⟩
  · intro i
    simpa using degreeSeq_pos hn i
  · simpa using degreeSeq_strict (J := J) hn
  · simpa only [neg_neg] using hc

end RPH.Sparse
