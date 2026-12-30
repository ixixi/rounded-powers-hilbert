module

public import RPH.OrderedLines

@[expose] public section


/-! Keep the actual coefficient loop returned by simultaneous continuation.
This lets the coefficient map and all the ordered lifts be evaluated at
the same path parameter, including the two endpoints. -/
noncomputable section
open Polynomial Finset Equiv
open scoped Classical unitInterval
namespace RPH.Ordered
open Groups RationalCover Critical
variable {n N : ℕ} {J : Type} [Fintype J] [Nonempty J]

theorem free_line_path (hd : 2 ≤ n+1) (hN : 0 < N) (hc : Fintype.card J = n+1)
    (v : Fin n → ℂ) (hg : Free (form (n+1) v)) (t : ℂ)
    (hs : (form (n+1) v - C t).Separable) (hn : (form (n+1) v - C t).eval 0 ≠ 0)
    (x : J → ℂ) (he : form (n+1) v - C t = ∏ i, (X - C (x i)))
    (π : Perm J) (a b : J → ℂ) (ha : ∀ i, a i ^ N = x i) (hb : ∀ i, b i ^ N = x (π i)) :
    ∃ (t₀ : Base (freePoints (form (n+1) v))) (γ : Path t₀ t₀) (y : I → J → ℂ),
      t₀.val = t ∧ (∀ i, Continuous fun u => y u i) ∧ y 0 = a ∧ y 1 = b ∧
      (∀ u i, y u i ≠ 0) ∧ ∀ u, ∏ i, (X - C (y u i ^ N)) = form (n+1) v - C (γ u).val := by
  let f := form (n+1) v
  have hf := form_degree hd v
  obtain ⟨_,h,hz,g⟩ := freeLine hd hf hg hN
  have ht : t ∉ freePoints f := by
    rw [freePoints,mem_insert,not_or]
    exact ⟨fun he => hn (by rw [eval_sub,eval_C,← he,sub_self]),regular_value hg.1 hs⟩
  let t₀ : Base (freePoints f) := ⟨t,ht⟩
  obtain ⟨e,rfl⟩ := start (t := t₀) h hc x _ he hs (fun _ => by rw [mul_one];exact id)
  obtain ⟨α,hα⟩ := LocalPermutation.free hd hf hg hN g e 1 π a b ha hb
  obtain ⟨γ,y,hy,hy₀,hy₁,hy'⟩ := track_power h g e π a b ha hb α hα
  refine ⟨t₀,γ,y,rfl,hy,hy₀,hy₁,fun u i h₀ => ?_,fun u => ?_⟩
  · obtain ⟨j,hj⟩ := hy' u
    exact values_ne hz j i ((hj i).symm.trans (by rw [h₀,zero_pow hN.ne']))
  obtain ⟨j,hj⟩ := hy' u
  exact (prod_congr rfl (fun i _ => congrArg (fun x => X - C x) (hj i))).trans
    (finish_poly v j hc)

theorem pair_line_path (hd : 2 ≤ n+1) (hN : 0 < N) (hc : Fintype.card J = n+1)
    (v : Fin n → ℂ) (hg : Pair (form (n+1) v)) (t : ℂ)
    (hs : (form (n+1) v - C t).Separable) (hp : (form (n+1) v - C t).eval 2 ≠ 0)
    (hm : (form (n+1) v - C t).eval (-2) ≠ 0)
    (x : J → ℂ) (he : form (n+1) v - C t = ∏ i, (X - C (x i)))
    (π : Perm J) (a b : J → ℂ) (ha : ∀ i, a i ≠ 0 ∧ a i ^ N + (a i ^ N)⁻¹ = x i)
    (hb : ∀ i, b i ≠ 0 ∧ b i ^ N + (b i ^ N)⁻¹ = x (π i)) :
    ∃ (t₀ : Base (pairPoints (form (n+1) v))) (γ : Path t₀ t₀) (y : I → J → ℂ),
      t₀.val = t ∧ (∀ i, Continuous fun u => y u i) ∧ y 0 = a ∧ y 1 = b ∧
      (∀ u i, y u i ≠ 0) ∧ ∀ u,
        ∏ i, (X - C (y u i ^ N + (y u i ^ N)⁻¹)) = form (n+1) v - C (γ u).val := by
  let f := form (n+1) v
  have hf := form_degree hd v
  obtain ⟨_,h,hpos,hneg⟩ := pairLine hd hf hg
  have ht : t ∉ pairPoints f := by
    rw [pairPoints,mem_insert,mem_insert,not_or,not_or]
    exact ⟨fun he => hp (by rw [eval_sub,eval_C,← he,sub_self]),
      fun he => hm (by rw [eval_sub,eval_C,← he,sub_self]),regular_value hg.1 hs⟩
  let t₀ : Base (pairPoints f) := ⟨t,ht⟩
  obtain ⟨e,rfl⟩ := start (t := t₀) h hc x _ he hs (fun _ => by rw [mul_one]; exact id)
  obtain ⟨W,hw⟩ := h.exists_over (by omega)
  have g := hw.covering h hpos hneg hN
  obtain ⟨α,hα⟩ := LocalPermutation.paired hd hf hg hN hw g e 1 π a b ha hb
  obtain ⟨γ,y,hy,hy₀,hy₁,hy'⟩ := track_pair h hw hN g e π a b ha hb α hα
  refine ⟨t₀,γ,y,rfl,hy,hy₀,hy₁,fun u i => ?_,fun u => ?_⟩
  · obtain ⟨j,hj⟩ := hy' u
    exact (hj i).1
  obtain ⟨j,hj⟩ := hy' u
  exact (prod_congr rfl (fun i _ => congrArg (fun x => X - C x) (hj i).2)).trans
    (finish_poly v j hc)

theorem product_line_path (hN : 0 < N) (hc : Fintype.card J = n+2)
    (v : Fin n → ℂ) (c : ℂ) (hc' : c ≠ 0) (hg : Product (n+2) (prodForm (n+2) c v))
    (t : ℂ) (hs : (prodForm (n+2) c v + C t * X).Separable)
    (x : J → ℂ) (he : prodForm (n+2) c v + C t * X = ∏ i, (X - C (x i)))
    (π : Perm J) (a b : J → ℂ) (ha : ∀ i, a i ^ N = x i) (hb : ∀ i, b i ^ N = x (π i))
    (hab : ∏ i, a i = ∏ i, b i) :
    ∃ (t₀ : Base (prodPoints (prodForm (n+2) c v))) (γ : Path t₀ t₀) (y : I → J → ℂ),
      t₀.val = t ∧ (∀ i, Continuous fun u => y u i) ∧ y 0 = a ∧ y 1 = b ∧
      (∀ u i, y u i ≠ 0) ∧ (∀ u, ∏ i, y u i = ∏ i, a i) ∧
      ∀ u, ∏ i, (X - C (y u i ^ N)) = prodForm (n+2) c v + C (γ u).val * X := by
  let f := prodForm (n+2) c v
  have hd : 2 ≤ n+2 := by omega
  have hf : f.eval 0 ≠ 0 := by unfold f; rw [prodForm_zero hd]; exact hc'
  obtain ⟨_,h,g⟩ := productLine hd hf hg hN
  let t₀ : Base (prodPoints f) := ⟨t,regular_product hf hg hs⟩
  obtain ⟨e,rfl⟩ := start (t := t₀) h hc x _ he hs
    (fun z => by rw [← neg_add',eval_neg,neg_eq_zero]; exact id)
  obtain ⟨α,hα⟩ := LocalPermutation.product hd hf hg hN g e 1 π a b ha hb _ hab rfl
  obtain ⟨γ,y,hy,hy₀,hy₁,hy'⟩ := track_power h g e π a b ha hb α hα
  have hr (u : I) : ∏ i, (X - C (y u i ^ N)) = f + C (γ u).val * X := by
    obtain ⟨j,hj⟩ := hy' u
    exact (prod_congr rfl (fun i _ => congrArg (fun x => X - C x) (hj i))).trans
      (finish_prod v c j hc)
  refine ⟨t₀,γ,y,rfl,hy,hy₀,hy₁,fun u i h₀ => ?_,?_,hr⟩
  · obtain ⟨j,hj⟩ := hy' u
    exact values_ne pole_avoid j i ((hj i).symm.trans (by rw [h₀,zero_pow hN.ne']))
  rw [← hy₀]
  exact fixed_on_path y hy hN v c (fun u => ⟨(γ u).val,hr u⟩)

end RPH.Ordered
