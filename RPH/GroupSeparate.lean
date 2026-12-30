module

public import RPH.GroupCoprime

@[expose] public section


/-! Separation in the full parameter family. -/
noncomputable section
open Polynomial RPH.Groups
open scoped Classical
namespace RPH.Joint
variable {n d k : ℕ}

theorem lower_coprime (hd : d+1 ≤ k) (hn : n ≤ k) (hn' : 0 < n) (hlt : n ≤ d)
    (c b : Fin (d+1) → ℤ) (hc : c (Fin.last d) ≠ 0) (u : ℤ) (c' b' : Fin n → ℤ) :
    IsCoprime (generic (factor hd c (offset b u))) (generic (factor hn c' b')) := by
  obtain ⟨x,hx⟩ := independent_constants k
  let j : Fin k := (Fin.last d).castLE hd
  obtain ⟨f,hf,hf'⟩ := line_map hx j
  let w (i : Fin n) := (c' i : ℂ) * x (i.castLE hn) + b' i
  have he : (generic (factor hn c' b')).map f = (monicFamily w).map RatFunc.C := by
    unfold param at hf'
    simp only [generic,factor,monic_map,map_add,map_mul,map_intCast,w]
    congr 1
    funext i
    have h : i.castLE hn ≠ j :=
      fun e => (i.isLt.trans_le hlt).ne (congrArg (fun t : Fin k => t.val) e)
    rw [hf' _ h]
  apply (isCoprime_map f).mp
  rw [he,factor_line f hd hf hf']
  exact line_coprime _ _ (shape hn' w).1.ne_zero _ _ _ hc

theorem shifts_coprime (hd : d ≤ k) (hp : 0 < d) (c b : Fin d → ℤ)
    (u v : ℤ) (huv : u ≠ v) :
    IsCoprime (generic (factor hd c (offset b u))) (generic (factor hd c (offset b v))) := by
  have he : factor hd c (offset b v) =
      factor hd c (offset b u) + C ((v-u : ℤ) : Params k ℚ) := by
    apply last_delta hp
    intro i
    simp only [offset]
    split_ifs <;> push_cast <;> ring
  let a : Functions k ℚ := ((v-u : ℤ) : Functions k ℚ)
  have ha : a ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr huv.symm)
  rw [generic,generic,he,Polynomial.map_add,map_C,map_intCast]
  refine ⟨-C a⁻¹,C a⁻¹,?_⟩
  have h : C a⁻¹ * C a = (1 : (Functions k ℚ)[X]) := by rw [← map_mul,inv_mul_cancel₀ ha,map_one]
  rw [show ((v-u : ℤ) : Functions k ℚ) = a from rfl]
  exact Eq.trans (by ring) h

end RPH.Joint
