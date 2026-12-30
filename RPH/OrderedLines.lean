module

public import RPH.OrderedFibre

@[expose] public section


/-! Join any two points of an ordered and lifted fibre by an actual
path that fixes every coefficient above the moving one. -/
noncomputable section
open Polynomial Finset Equiv
open scoped Classical unitInterval
namespace RPH.Ordered
open Groups RationalCover Critical
variable {n N : ℕ} {J : Type} [Fintype J] [Nonempty J]

theorem free_line (hd : 2 ≤ n+1) (hN : 0 < N) (hc : Fintype.card J = n+1)
    (v : Fin n → ℂ) (hg : Free (form (n+1) v)) (t : ℂ)
    (hs : (form (n+1) v - C t).Separable) (hn : (form (n+1) v - C t).eval 0 ≠ 0)
    (x : J → ℂ) (he : form (n+1) v - C t = ∏ i, (X - C (x i)))
    (π : Perm J) (a b : J → ℂ) (ha : ∀ i, a i ^ N = x i) (hb : ∀ i, b i ^ N = x (π i)) :
    ∃ y : I → J → ℂ, (∀ i, Continuous fun u => y u i) ∧ y 0 = a ∧ y 1 = b ∧
      (∀ u i, y u i ≠ 0) ∧ ∀ u, ∃ r, ∏ i, (X - C (y u i ^ N)) = form (n+1) v - C r := by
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
  refine ⟨y,hy,hy₀,hy₁,fun u i h₀ => ?_,fun u => ?_⟩
  · obtain ⟨j,hj⟩ := hy' u
    exact values_ne hz j i ((hj i).symm.trans (by rw [h₀,zero_pow hN.ne']))
  obtain ⟨j,hj⟩ := hy' u
  exact ⟨_,(prod_congr rfl (fun i _ => congrArg (fun x => X - C x) (hj i))).trans
    (finish_poly v j hc)⟩

theorem pair_line (hd : 2 ≤ n+1) (hN : 0 < N) (hc : Fintype.card J = n+1)
    (v : Fin n → ℂ) (hg : Pair (form (n+1) v)) (t : ℂ)
    (hs : (form (n+1) v - C t).Separable) (hp : (form (n+1) v - C t).eval 2 ≠ 0)
    (hm : (form (n+1) v - C t).eval (-2) ≠ 0)
    (x : J → ℂ) (he : form (n+1) v - C t = ∏ i, (X - C (x i)))
    (π : Perm J) (a b : J → ℂ) (ha : ∀ i, a i ≠ 0 ∧ a i ^ N + (a i ^ N)⁻¹ = x i)
    (hb : ∀ i, b i ≠ 0 ∧ b i ^ N + (b i ^ N)⁻¹ = x (π i)) :
    ∃ y : I → J → ℂ, (∀ i, Continuous fun u => y u i) ∧ y 0 = a ∧ y 1 = b ∧
      (∀ u i, y u i ≠ 0) ∧ ∀ u, ∃ r,
        ∏ i, (X - C (y u i ^ N + (y u i ^ N)⁻¹)) = form (n+1) v - C r := by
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
  refine ⟨y,hy,hy₀,hy₁,fun u i => ?_,fun u => ?_⟩
  · obtain ⟨j,hj⟩ := hy' u
    exact (hj i).1
  obtain ⟨j,hj⟩ := hy' u
  exact ⟨_,(prod_congr rfl (fun i _ => congrArg (fun x => X - C x) (hj i).2)).trans
    (finish_poly v j hc)⟩

omit [Nonempty J] in
theorem fixed_on_path (y : I → J → ℂ) (hy : ∀ i, Continuous fun u => y u i)
    (hN : 0 < N) (v : Fin n → ℂ) (c : ℂ)
    (he : ∀ u, ∃ t, ∏ i, (X - C (y u i ^ N)) = prodForm (n+2) c v + C t * X) :
    ∀ u, ∏ i, y u i = ∏ i, y 0 i := by
  let Z := (nthRoots N ((-1 : ℂ) ^ Fintype.card J * c)).toFinset
  have hz (u : I) : ∏ i, y u i ∈ Z := by
    obtain ⟨t,ht⟩ := he u
    have hh := congrArg (Polynomial.eval 0) ht
    simp only [eval_prod, eval_sub, eval_X, zero_sub, eval_C, eval_add,
      eval_mul,mul_zero,add_zero,prodForm_zero (by omega : 2 ≤ n+2)] at hh
    apply Multiset.mem_toFinset.mpr
    rw [mem_nthRoots hN,← hh,show (-1 : ℂ)^Fintype.card J = ∏ _i : J, (-1 : ℂ) by simp,
      ← prod_mul_distrib,← prod_pow]
    simp
  let f : I → Z := fun u => ⟨_,hz u⟩
  have hf : Continuous f := (continuous_finsetProd _ fun i _ => hy i).subtype_mk hz
  exact fun u => congrArg Subtype.val ((inferInstance : PreconnectedSpace I).constant
    (f := f) (x := u) (y := 0) hf)

theorem product_line (hN : 0 < N) (hc : Fintype.card J = n+2)
    (v : Fin n → ℂ) (c : ℂ) (hc' : c ≠ 0) (hg : Product (n+2) (prodForm (n+2) c v))
    (t : ℂ) (hs : (prodForm (n+2) c v + C t * X).Separable)
    (x : J → ℂ) (he : prodForm (n+2) c v + C t * X = ∏ i, (X - C (x i)))
    (π : Perm J) (a b : J → ℂ) (ha : ∀ i, a i ^ N = x i) (hb : ∀ i, b i ^ N = x (π i))
    (hab : ∏ i, a i = ∏ i, b i) :
    ∃ y : I → J → ℂ, (∀ i, Continuous fun u => y u i) ∧ y 0 = a ∧ y 1 = b ∧
      (∀ u i, y u i ≠ 0) ∧ (∀ u, ∏ i, y u i = ∏ i, a i) ∧
      ∀ u, ∃ r, ∏ i, (X - C (y u i ^ N)) = prodForm (n+2) c v + C r * X := by
  let f := prodForm (n+2) c v
  have hd : 2 ≤ n+2 := by omega
  have hf : f.eval 0 ≠ 0 := by unfold f; rw [prodForm_zero hd]; exact hc'
  obtain ⟨_,h,g⟩ := productLine hd hf hg hN
  let t₀ : Base (prodPoints f) := ⟨t,regular_product hf hg hs⟩
  obtain ⟨e,rfl⟩ := start (t := t₀) h hc x _ he hs
    (fun z => by rw [← neg_add',eval_neg,neg_eq_zero]; exact id)
  obtain ⟨α,hα⟩ := LocalPermutation.product hd hf hg hN g e 1 π a b ha hb _ hab rfl
  obtain ⟨γ,y,hy,hy₀,hy₁,hy'⟩ := track_power h g e π a b ha hb α hα
  have hr (u : I) : ∃ r, ∏ i, (X - C (y u i ^ N)) = f + C r * X := by
    obtain ⟨j,hj⟩ := hy' u
    exact ⟨_,(prod_congr rfl (fun i _ => congrArg (fun x => X - C x) (hj i))).trans
      (finish_prod v c j hc)⟩
  refine ⟨y,hy,hy₀,hy₁,fun u i h₀ => ?_,?_,hr⟩
  · obtain ⟨j,hj⟩ := hy' u
    exact values_ne pole_avoid j i ((hj i).symm.trans (by rw [h₀,zero_pow hN.ne']))
  rw [← hy₀]
  exact fixed_on_path y hy hN v c hr

end RPH.Ordered
