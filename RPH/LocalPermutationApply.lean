module

public import RPH.LocalPermutationGenerators

@[expose] public section


/-! Simultaneous transport over the actual three lines of coefficients. -/
noncomputable section
open Polynomial Equiv RPH.RationalCover RPH.LabelTransport
open scoped Classical
namespace RPH.LocalPermutation
variable {L : Type*} [DecidableEq L] [Fintype L] [Nonempty L] {f : ℂ[X]} {d N : ℕ}

omit [DecidableEq L] [Nonempty L] in
theorem card_label {p q : ℂ[X]} {V : Finset ℂ} {t : Base V}
    (h : Regular p q V d) (e : L ≃ Fiber p q V t) : Fintype.card L = d := by
  rw [← Nat.card_eq_fintype_card,Nat.card_congr e,h.card]

theorem free {t : Base (freePoints f)} (hd : 2 ≤ d) (hf : f.natDegree = d)
    (h : Critical.Free f) (hN : 0 < N)
    (g : Regular (power f N) (power 1 N) (freePoints f) (d * N))
    (e : L ≃ Fiber f 1 (freePoints f) t) (π τ : Perm L) (y z : L → ℂ)
    (hy : ∀ k, (y k)^N = values e (π k)) (hz : ∀ k, (z k)^N = values e (τ k)) :
    ∃ α : FundamentalGroup (Base (freePoints f)) t,
      ∀ k, powerAction g e α ⟨(π k,y k),hy k⟩ = ⟨(τ k,z k),hz k⟩ := by
  let _ : NeZero N := ⟨hN.ne'⟩
  obtain ⟨_,hr,ha,_⟩ := freeLine hd hf h hN
  obtain ⟨j,hj,hj'⟩ := free_chart hd hf h
  let r := fun s : RootSheets N (values e) => s.val.1
  have hb (i : ↥(critical f)) : Near (j (.inl i)) (Swap hr e r (powerAction g e)) := by
    refine power_swap hr g hN ha e (poly_branch hf h.1 (by rw [hj]; exact i.property)) ?_
    intro x hx
    rw [hj,mul_one,eval_sub,eval_C,sub_eq_zero] at hx
    exact fun he => other_value h.1 h.2 _ i.property (hx.symm.trans (congrArg f.eval he))
  have hc (i : Unit) : Near (j (.inr i)) (Only r (powerAction g e)) := by
    exact power_single hr g hN ha e (by rw [hj']; exact poly_other hf h.2) (by simp [hj'])
  obtain ⟨γ,δ,hg,ht,hu⟩ := split j _ _ hb hc
  unfold Swap at ht
  unfold Only at hu
  choose u v hne ht ho hs using ht
  choose w hw using hu
  have hn : Fintype.card ↥(critical f) + 1 = Fintype.card L := by
    rw [Fintype.card_coe,critical_count h.1 hf,card_label hr e]
    omega
  exact free_loop (Complex.isPrimitiveRoot_exp N hN.ne') hr g ha e u v hne hn γ δ hg
    ht ho hs w hw π τ y z hy hz

theorem product {t : Base (prodPoints f)} (hd : 2 ≤ d) (hf : f.eval 0 ≠ 0)
    (h : Critical.Product d f) (hN : 0 < N)
    (g : Regular (power (-f) N) (power X N) (prodPoints f) (d * N))
    (e : L ≃ Fiber (-f) X (prodPoints f) t) (π τ : Perm L) (y z : L → ℂ)
    (hy : ∀ k, (y k)^N = values e (π k)) (hz : ∀ k, (z k)^N = values e (τ k))
    (ρ : ℂ) (hyρ : ∏ k, y k = ρ) (hzρ : ∏ k, z k = ρ) :
    ∃ α : FundamentalGroup (Base (prodPoints f)) t,
      ∀ k, powerAction g e α ⟨(π k,y k),hy k⟩ = ⟨(τ k,z k),hz k⟩ := by
  let _ : NeZero N := ⟨hN.ne'⟩
  obtain ⟨hc,hr,_⟩ := productLine hd hf h hN
  let P := Swap hr e (fun s => s.val.1) (powerAction g e)
  have hb (i : ↥(prodPoints f)) : Near i P := by
    have hi := product_branch hd hf h i.property
    exact power_swap hr g hN pole_avoid e hi (fun x hx => by simpa using hi.1.den x hx)
  obtain ⟨γ,hg,ht⟩ := generators (Equiv.refl _) (fun _ => P) hb
  unfold P Swap at ht
  choose u v hne ht ho hs using ht
  have hn : Fintype.card ↥(prodPoints f) = Fintype.card L := by
    rw [Fintype.card_coe,hc,card_label hr e]
  exact power_product_loop (Complex.isPrimitiveRoot_exp N hN.ne') hr g pole_avoid e
    u v hne hn γ hg ht ho hs π τ y z hy hz ρ hyρ hzρ

theorem paired {t : Base (pairPoints f)} {W : Finset ℂ} (hd : 2 ≤ d)
    (hf : f.natDegree = d) (h : Critical.Pair f) (hN : 0 < N)
    (hw : Over f (pairPoints f) W) (g : IsCoveringMap (hw.project N))
    (e : L ≃ Fiber f 1 (pairPoints f) t) (π τ : Perm L) (y z : L → ℂ)
    (hy : ∀ k, y k ≠ 0 ∧ (y k)^N + ((y k)^N)⁻¹ = values e (π k))
    (hz : ∀ k, z k ≠ 0 ∧ (z k)^N + ((z k)^N)⁻¹ = values e (τ k)) :
    ∃ α : FundamentalGroup (Base (pairPoints f)) t,
      ∀ k, pairedAction hw hN g e α ⟨(π k,y k),hy k⟩ = ⟨(τ k,z k),hz k⟩ := by
  obtain ⟨_,hr,hp,hm⟩ := pairLine hd hf h
  obtain ⟨j,hj,hj'⟩ := pair_chart hd hf h
  let r := fun s : PairSheets N (values e) => s.val.1
  have hb (i : ↥(critical f)) : Near (j (.inl i)) (Swap hr e r (pairedAction hw hN g e)) := by
    refine pair_swap hr hw hp hm g hN e (poly_branch hf h.1 (by rw [hj]; exact i.property)) ?_ ?_
    · rw [hj]; exact other_value h.1 h.2.2.1 _ i.property
    · rw [hj]; exact other_value h.1 h.2.2.2 _ i.property
  have hc (i : Bool) : Near (j (.inr i)) (Only r (pairedAction hw hN g e)) := by
    refine pair_single hr hw hp hm g hN e ?_ (signed i) (hj' i).symm h.2.1 ?_
    · rw [hj']
      cases i
      · exact poly_other hf h.2.2.1
      · exact poly_other hf h.2.2.2
    · cases i <;> simp [signed]
  obtain ⟨γ,δ,hg,ht,hu⟩ := split j _ _ hb hc
  unfold Swap at ht
  unfold Only at hu
  choose u v hne ht ho hs using ht
  choose w hw' using hu
  have hn : Fintype.card ↥(critical f) + 1 = Fintype.card L := by
    rw [Fintype.card_coe,critical_count h.1 hf,card_label hr e]
    omega
  exact pair_loop hw hN hr hp hm g e u v hne hn γ δ hg ht ho hs w hw' π τ y z hy hz

end RPH.LocalPermutation
