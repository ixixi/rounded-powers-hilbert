module

public import RPH.LocalPermutationPairDeck

@[expose] public section


/-! At either additional puncture of the reciprocal pencil, the support
is the whole of exactly one block. -/
noncomputable section
open Polynomial Equiv RPH.RationalCover RPH.LabelTransport
open scoped Classical
namespace RPH.LocalPermutation

variable {V W : Finset ℂ} {v : ↥V} {t : Base V} {N d : ℕ} {f : ℂ[X]} {L : Type*}

def OneBlock (hw : Over f V W) (g : IsCoveringMap (hw.project N))
    (hN : 0 < N) (e : L ≃ Fiber f 1 V t) (γ : FundamentalGroup (Base V) t) : Prop :=
  ∃! i : L, ∀ s : PairSheets N (values e), pairedAction hw hN g e γ s ≠ s ↔ s.val.1 = i

theorem one_block (hw : Over f V W) (g : IsCoveringMap (hw.project N))
    (hN : 0 < N) (e : L ≃ Fiber f 1 V t) (hp : f.eval 2 ∈ V) (hm : f.eval (-2) ∈ V)
    (γ : FundamentalGroup (Base V) t)
    (ho : Only (fun s => s.val.1) (pairedAction hw hN g e) γ)
    (he : ∃ s, pairedAction hw hN g e γ s ≠ s) : OneBlock hw g hN e γ := by
  let _ : NeZero N := ⟨hN.ne'⟩
  have hζ := Complex.isPrimitiveRoot_exp N hN.ne'
  obtain ⟨s,hs⟩ := he
  obtain ⟨i,hi⟩ := ho
  have hsi : s.val.1 = i := Classical.byContradiction fun h => hs (hi s h)
  refine ⟨i,?_,fun j hj => ((hj s).mp hs).symm.trans hsi⟩
  intro y
  refine ⟨fun hy => Classical.byContradiction fun h => hy (hi y h),?_⟩
  intro hy hy'
  obtain ⟨k,hk,_⟩ := pair_regular (w := values e) hζ
    (fun j => fiber_avoids t hp (e j)) (fun j => fiber_avoids t hm (e j)) y s
      (hy.trans hsi.symm)
  have H := DFunLike.congr_fun (pair_commutes hζ hw g e γ k).eq y
  rw [Perm.mul_apply,Perm.mul_apply,hk,hy',hk] at H
  exact hs H

theorem pair_exact (hf : f.natDegree = d) (h : Critical.Pair f)
    (hr : Regular f 1 V d) (hw : Over f V W)
    (hp : f.eval 2 ∈ V) (hm : f.eval (-2) ∈ V)
    (g : IsCoveringMap (hw.project N)) (hN : 0 < N)
    (e : L ≃ Fiber f 1 V t) (hv : v.val = f.eval 2 ∨ v.val = f.eval (-2)) :
    Near v (OneBlock hw g hN e) := by
  have H : ∃ a : ℂ, (a = 1 ∨ a = -1) ∧ v.val = f.eval (2*a) ∧
      ∀ x, f.derivative.eval x = 0 → f.eval x ≠ f.eval (2*a) := by
    rcases hv with hv | hv
    · exact ⟨1,.inl rfl,by simpa using hv,by simpa using h.2.2.1⟩
    · exact ⟨-1,.inr rfl,by simpa using hv,by simpa using h.2.2.2⟩
  obtain ⟨a,ha,hv',hc⟩ := H
  have hd : f.derivative.eval (2*a) ≠ 0 := fun h => hc (2*a) h rfl
  have hb : Unbranched f 1 d v.val := by rw [hv']; exact poly_other hf hc
  have hs : 2*a = 2 ∨ 2*a = -2 := by rcases ha with rfl | rfl <;> simp
  obtain ⟨δ,hδ,hu⟩ := pair_single hr hw hp hm g hN e hb (2*a) hv'.symm h.2.1 hs
  obtain ⟨ε,hε,hh⟩ := pair_arc hv' ha hd hN
  refine ⟨min δ ε,lt_min hδ hε,?_⟩
  intro b hsmall
  obtain ⟨A,hA,hA'⟩ := hh b.radius (lt_min_iff.mp hsmall).2
  exact one_block hw g hN e hp hm b.cls (hu b (lt_min_iff.mp hsmall).1)
    (moved_pair hw g hN e b A hA hA')

end RPH.LocalPermutation
