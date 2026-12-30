module

public import RPH.OrderedPathLines

@[expose] public section


/-! Paths between arbitrary ordered lifts above the same generic coefficient
tuple, with separability and marked-value avoidance at every time. -/
noncomputable section
open Polynomial Equiv
open scoped Classical unitInterval
namespace RPH.Ordered
open Groups Critical RationalCover
variable {s N : ℕ} {K : Type} [Field K] [Algebra ℂ K]

theorem path_permutation {J : Type} [Fintype J] (x z : J → ℂ)
    (h : ∏ i, (X - C (z i)) = ∏ i, (X - C (x i))) :
    ∃ π : Perm J, ∀ i, z i = x (π i) := by
  obtain ⟨π,hπ⟩ := FreeClosure.perm_of_prod (fun i => -z i) (fun i => -x i)
    (by simpa only [map_neg,← sub_eq_add_neg] using h)
  exact ⟨π,fun i => neg_injective (hπ i)⟩

theorem path_last (v : Fin (s+1) → ℂ) (r : I → ℂ) (hr : Continuous r)
    (h0 : r 0 = v (Fin.last s)) (h1 : r 1 = v (Fin.last s)) :
    ∃ w : I → Fin (s+1) → ℂ, (∀ i, Continuous fun u => w u i) ∧ w 0 = v ∧ w 1 = v ∧
      (∀ u, w u ∘ Fin.castSucc = v ∘ Fin.castSucc) ∧ ∀ u, w u (Fin.last s) = r u := by
  let w (u : I) : Fin (s+1) → ℂ := Fin.snoc (v ∘ Fin.castSucc) (r u)
  have eq (u : I) (hu : r u = v (Fin.last s)) : w u = v := by
    funext i
    cases i using Fin.lastCases <;> simp [w,hu]
  refine ⟨w,?_,eq 0 h0,eq 1 h1,fun u => ?_,fun u => by simp [w]⟩
  · intro i
    cases i using Fin.lastCases
    · simpa only [w,Fin.snoc_last] using hr
    · simp only [w,Fin.snoc_castSucc]
      exact continuous_const
  · funext i
    simp [w]

theorem path_avoid {p : ℂ[X]} {V : Finset ℂ} {z : ℂ} (t : Base V) (h : p.eval z ∈ V) :
    (p - C t.val).eval z ≠ 0 := by
  rw [eval_sub,eval_C,sub_ne_zero]
  exact fun he => t.property (he ▸ h : t.val ∈ V)

theorem free_between (hd : 2 ≤ s+1) (hn : 0 < N)
    (v : Fin (s+1) → K) (hi : AlgebraicIndependent ℂ v) (e : K ≃+* ℂ)
    (a b : Fin (s+1) → ℂ)
    (ha : monicFamily (e ∘ v) = ∏ i, (X - C (a i ^ N)))
    (hb : monicFamily (e ∘ v) = ∏ i, (X - C (b i ^ N))) :
    ∃ (w y : I → Fin (s+1) → ℂ),
      (∀ i, Continuous fun u => w u i) ∧ (∀ i, Continuous fun u => y u i) ∧
      w 0 = e ∘ v ∧ w 1 = e ∘ v ∧ y 0 = a ∧ y 1 = b ∧
      (∀ u, w u ∘ Fin.castSucc = (e ∘ v) ∘ Fin.castSucc) ∧
      ∀ u, (monicFamily (w u)).Separable ∧ (monicFamily (w u)).eval 0 ≠ 0 ∧
        (∀ i, y u i ≠ 0) ∧ monicFamily (w u) = ∏ i, (X - C (y u i ^ N)) := by
  obtain ⟨π,hπ⟩ := path_permutation (fun i => a i ^ N) (fun i => b i ^ N) (hb.symm.trans ha)
  obtain ⟨hs,h₀,_,_⟩ := ordinary_points e v hi
  rw [split_constant] at hs h₀ ha
  obtain ⟨hg,_⟩ := ordinary_guard e hd _ (hi.comp Fin.castSucc (Fin.castSucc_injective _))
  obtain ⟨t,γ,y,ht,hy,h0,h1,hy',he⟩ := free_line_path hd hn (Fintype.card_fin _)
    _ hg _ hs h₀ _ ha π a b (fun i => rfl) hπ
  obtain ⟨w,hw,w0,w1,hpre,hl⟩ := path_last (e ∘ v) (fun u => -(γ u).val)
    γ.continuous.subtype_val.neg (by rw [γ.source,ht,neg_neg]) (by rw [γ.target,ht,neg_neg])
  have hr := (freeLine hd (form_degree hd _) hg hn).2.1
  refine ⟨w,y,hw,hy,w0,w1,h0,h1,hpre,fun u => ?_⟩
  rw [split_constant,hpre,hl,neg_neg]
  refine ⟨?_,path_avoid (γ u) (Finset.mem_insert_self _ _),hy' u,(he u).symm⟩
  have h := hr.separable (γ u)
  rw [mul_one] at h
  exact h

theorem pair_between (hd : 2 ≤ s+1) (hn : 0 < N)
    (v : Fin (s+1) → K) (hi : AlgebraicIndependent ℂ v) (e : K ≃+* ℂ)
    (a b : Fin (s+1) → ℂ) (ha0 : ∀ i, a i ≠ 0) (hb0 : ∀ i, b i ≠ 0)
    (ha : monicFamily (e ∘ v) = ∏ i, (X - C (a i ^ N + (a i ^ N)⁻¹)))
    (hb : monicFamily (e ∘ v) = ∏ i, (X - C (b i ^ N + (b i ^ N)⁻¹))) :
    ∃ (w y : I → Fin (s+1) → ℂ),
      (∀ i, Continuous fun u => w u i) ∧ (∀ i, Continuous fun u => y u i) ∧
      w 0 = e ∘ v ∧ w 1 = e ∘ v ∧ y 0 = a ∧ y 1 = b ∧
      (∀ u, w u ∘ Fin.castSucc = (e ∘ v) ∘ Fin.castSucc) ∧
      ∀ u, (monicFamily (w u)).Separable ∧ (monicFamily (w u)).eval 2 ≠ 0 ∧
        (monicFamily (w u)).eval (-2) ≠ 0 ∧ (∀ i, y u i ≠ 0) ∧
        monicFamily (w u) = ∏ i, (X - C (y u i ^ N + (y u i ^ N)⁻¹)) := by
  obtain ⟨π,hπ⟩ := path_permutation (fun i => a i ^ N + (a i ^ N)⁻¹)
    (fun i => b i ^ N + (b i ^ N)⁻¹) (hb.symm.trans ha)
  obtain ⟨hs,_,hp,hm⟩ := ordinary_points e v hi
  rw [split_constant] at hs hp hm ha
  obtain ⟨_,hg⟩ := ordinary_guard e hd _ (hi.comp Fin.castSucc (Fin.castSucc_injective _))
  obtain ⟨t,γ,y,ht,hy,h0,h1,hy',he⟩ := pair_line_path hd hn (Fintype.card_fin _)
    _ hg _ hs hp hm _ ha π a b (fun i => ⟨ha0 i,rfl⟩) (fun i => ⟨hb0 i,hπ i⟩)
  obtain ⟨w,hw,w0,w1,hpre,hl⟩ := path_last (e ∘ v) (fun u => -(γ u).val)
    γ.continuous.subtype_val.neg (by rw [γ.source,ht,neg_neg]) (by rw [γ.target,ht,neg_neg])
  obtain ⟨_,hr,hp',hm'⟩ := pairLine hd (form_degree hd _) hg
  refine ⟨w,y,hw,hy,w0,w1,h0,h1,hpre,fun u => ?_⟩
  rw [split_constant,hpre,hl,neg_neg]
  refine ⟨?_,path_avoid (γ u) hp',path_avoid (γ u) hm',hy' u,(he u).symm⟩
  have h := hr.separable (γ u)
  rw [mul_one] at h
  exact h

theorem product_between (hn : 0 < N)
    (v : Fin (s+1) → K) (hi : AlgebraicIndependent ℂ v) (e : K ≃+* ℂ)
    (c : ℂ) (hc : c ≠ 0) (a b : Fin (s+2) → ℂ)
    (ha : monicFamily (Fin.snoc (e ∘ v) (e (algebraMap ℂ K c))) = ∏ i, (X - C (a i ^ N)))
    (hb : monicFamily (Fin.snoc (e ∘ v) (e (algebraMap ℂ K c))) = ∏ i, (X - C (b i ^ N)))
    (hab : ∏ i, a i = ∏ i, b i) :
    ∃ (w : I → Fin (s+1) → ℂ) (y : I → Fin (s+2) → ℂ),
      (∀ i, Continuous fun u => w u i) ∧ (∀ i, Continuous fun u => y u i) ∧
      w 0 = e ∘ v ∧ w 1 = e ∘ v ∧ y 0 = a ∧ y 1 = b ∧
      (∀ u, w u ∘ Fin.castSucc = (e ∘ v) ∘ Fin.castSucc) ∧
      (∀ u, ∏ i, y u i = ∏ i, a i) ∧
      ∀ u, (monicFamily (Fin.snoc (w u) (e (algebraMap ℂ K c)))).Separable ∧
        (monicFamily (Fin.snoc (w u) (e (algebraMap ℂ K c)))).eval 0 ≠ 0 ∧
        (∀ i, y u i ≠ 0) ∧
        monicFamily (Fin.snoc (w u) (e (algebraMap ℂ K c))) = ∏ i, (X - C (y u i ^ N)) := by
  obtain ⟨π,hπ⟩ := path_permutation (fun i => a i ^ N) (fun i => b i ^ N) (hb.symm.trans ha)
  have hs := product_points e v hi hc
  have hd : 2 ≤ s+2 := by omega
  have hc' : e (algebraMap ℂ K c) ≠ 0 :=
    (map_ne_zero_iff _ e.injective).mpr ((map_ne_zero_iff _ (algebraMap ℂ K).injective).mpr hc)
  have hg := product_guard e hd hc (v ∘ Fin.castSucc) (hi.comp Fin.castSucc (Fin.castSucc_injective _))
  rw [split_linear] at ha hs
  simp only [Function.comp_def,Fin.snoc_castSucc,Fin.snoc_last] at ha hs
  obtain ⟨t,γ,y,ht,hy,h0,h1,hy',hprod,he⟩ := product_line_path hn (Fintype.card_fin _)
    _ _ hc' hg _ hs _ ha π a b (fun i => rfl) hπ hab
  obtain ⟨w,hw,w0,w1,hpre,hl⟩ := path_last (e ∘ v) (fun u => (γ u).val)
    γ.continuous.subtype_val (by rw [γ.source,ht];rfl) (by rw [γ.target,ht];rfl)
  have hv : (prodForm (s+2) (e (algebraMap ℂ K c)) (e ∘ v ∘ Fin.castSucc)).eval 0 ≠ 0 := by
    rw [prodForm_zero hd]
    exact hc'
  have hr := (productLine hd hv hg hn).2.1
  refine ⟨w,y,hw,hy,w0,w1,h0,h1,hpre,hprod,fun u => ?_⟩
  have eq : monicFamily (Fin.snoc (w u) (e (algebraMap ℂ K c))) =
      prodForm (s+2) (e (algebraMap ℂ K c)) (e ∘ v ∘ Fin.castSucc) + C (γ u).val * X := by
    rw [split_linear,Fin.snoc_last,Fin.snoc_castSucc,hl]
    have hh (i : Fin s) : w u i.castSucc = e (v i.castSucc) := congrFun (hpre u) i
    simp only [Function.comp_def,Fin.snoc_castSucc,hh]
  rw [eq]
  refine ⟨?_,?_,hy' u,(he u).symm⟩
  · have h := hr.separable (γ u)
    rw [← neg_add',Separable,derivative_neg,IsCoprime.neg_neg_iff] at h
    exact h
  · simpa only [eval_add,eval_mul,eval_X,mul_zero,add_zero] using hv

end RPH.Ordered
