module

public import RPH.OrderedOrdinary

@[expose] public section


/-! Moving the linear coefficient while keeping the prescribed
product. The extra coordinate is recovered all along the path. -/
noncomputable section
open Polynomial Finset Equiv
open scoped Classical unitInterval
namespace RPH.Ordered
open FreeClosure Critical Groups
variable {s d N : ℕ} {K : Type} [Field K] [Algebra ℂ K]

theorem path_product (hn : 0 < N) (e : K ≃+* ℂ)
    (v : Fin (s+1) → K) (hi : AlgebraicIndependent ℂ v) {c : ℂ} (h : c ≠ 0)
    (x : Index (s+1) → ℂ)
    (he : monicFamily (Fin.snoc (e ∘ v) (e (algebraMap ℂ K c))) = ∏ i, (X - C (x i)))
    (π : Perm (Index (s+1))) (a z : Index (s+1) → ℂ)
    (ha : ∀ i, a i ^ N = x i) (hz : ∀ i, z i ^ N = x (π i))
    (haz : ∏ i, a i = ∏ i, z i) :
    ∃ y : I → Index (s+1) → ℂ, (∀ i, Continuous fun u => y u i) ∧ y 0 = a ∧ y 1 = z ∧
      (∀ u i, y u i ≠ 0) ∧ (∀ u, ∏ i, y u i = ∏ i, a i) ∧
      ∀ u, ∃ r, ∏ i, (X - C (y u i ^ N)) =
        prodForm (s+2) (e (algebraMap ℂ K c)) (e ∘ v ∘ Fin.castSucc) + C r * X := by
  have hs := product_points e v hi h
  have h₀ : e (algebraMap ℂ K c) ≠ 0 :=
    (map_ne_zero_iff _ e.injective).mpr ((map_ne_zero_iff _ (algebraMap ℂ K).injective).mpr h)
  have hg := product_guard e (by omega : 2 ≤ s+2) h (v ∘ Fin.castSucc)
    (hi.comp Fin.castSucc (Fin.castSucc_injective _))
  rw [split_linear] at he hs
  simp only [Function.comp_def,Fin.snoc_castSucc,Fin.snoc_last] at he hs
  exact product_line hn (by simp [Index]) _ _ h₀ hg _ hs _ he π a z ha hz haz

omit [Algebra ℂ K] in
theorem scale_prod {J : Type} [Fintype J] (e : K ≃+* ℂ) (l : ℂˣ) (x : J → Kˣ) :
    ∏ i, scale e l (x i) = l.val ^ Fintype.card J * e ↑(∏ i, x i) := by
  simp only [scale,prod_mul_distrib,prod_const,card_univ,← map_prod]
  rw [show (↑(∏ i, x i) : K) = ∏ i, ↑(x i) from map_prod (Units.coeHom K) x univ]

theorem scale_lifted (e : K ≃+* ℂ) (l ρ : ℂˣ) (f : A s →ₐ[ℂ] K) :
    ∏ i, (scale e l ∘ push f ∘ lifted s ρ) i =
      l.val ^ Fintype.card (Index s) * e (algebraMap ℂ K ρ) := by
  rw [show scale e l ∘ push f ∘ lifted s ρ =
    fun i => scale e l ((push f ∘ lifted s ρ) i) from rfl]
  rw [scale_prod,lifted,fill_map,fill_product,cunit_val]

theorem unscale_product (e : K ≃+* ℂ) (l ρ : ℂˣ) (y : Index s → ℂ)
    (hy : ∀ i, y i ≠ 0)
    (he : ∏ i, y i = l.val ^ Fintype.card (Index s) * e (algebraMap ℂ K ρ)) :
    ∏ i, unscale e l (y i) (hy i) = cunit K ρ := by
  have h := scale_prod e l (fun i => unscale e l (y i) (hy i))
  simp only [scale_unscale,he] at h
  apply Units.ext
  exact e.injective (mul_left_cancel₀ (pow_ne_zero _ l.ne_zero) h.symm)

theorem prescribed_last (f : A (s+1) →ₐ[ℂ] K) (ρ : ℂˣ) :
    topE (s+2) (f ∘ prodVars (s+1) N ρ) (Fin.last (s+1)) =
      algebraMap ℂ K ↑(ρ ^ N) := by
  let v := f ∘ prodVars (s+1) N ρ
  have hc : Fintype.card (Index (s+1)) = s+2 := by simp [Index]
  change MvPolynomial.aeval v (MvPolynomial.esymm (Index (s+1)) ℂ (s+2)) = _
  have he : MvPolynomial.aeval v (MvPolynomial.esymm (Index (s+1)) ℂ (s+2)) =
      ∏ i, v i := by
    unfold MvPolynomial.esymm
    rw [← hc,← Finset.card_univ,powersetCard_self]
    simp
  rw [he]
  unfold v prodVars lifted
  rw [powered_map,fill_map]
  change ∏ i, Units.coeHom K ((fill ρ (push f ∘ Y) i)^N) = _
  rw [← map_prod,prod_pow,fill_product,← map_pow]
  rfl

attribute [local instance 2000] chartAlgebra
set_option maxHeartbeats 700000 in
theorem product_transfer (hd : d ≤ s) (hn : 0 < N) (ρ : ℂˣ)
    (p : A (s+1)) (hp : Over (topE d (prodVars (s+1) N ρ)) p)
    (e : K ≃+* ℂ) (f g : A (s+1) →ₐ[ℂ] K)
    (hi : AlgebraicIndependent ℂ (f ∘ topE (s+1) (prodVars (s+1) N ρ)))
    (π : Perm (Index (s+1))) (h : ∀ i, f (prodVars (s+1) N ρ i) = g (prodVars (s+1) N ρ (π i))) :
    f p = g p := by
  obtain ⟨l,hl⟩ := unit_root hn (-1)
  let v := prodVars (s+1) N ρ
  let a := scale e l ∘ push f ∘ lifted (s+1) ρ
  let z := scale e l ∘ push g ∘ lifted (s+1) ρ
  let x (i : Index (s+1)) := -e (f (v i))
  have ha (i) : a i ^ N = x i := value_scaled e l hl false f (lifted _ ρ i)
  have hz (i) : z i ^ N = x (π.symm i) := by
    unfold x v
    rw [h,apply_symm_apply]
    exact value_scaled e l hl false g (lifted _ ρ i)
  have haz : ∏ i, a i = ∏ i, z i := (scale_lifted e l ρ f).trans (scale_lifted e l ρ g).symm
  have hc : Fintype.card (Index (s+1)) = s+2 := by simp [Index]
  have he : monicFamily (Fin.snoc (e ∘ topE (s+1) (f ∘ v))
      (e (algebraMap ℂ K ↑(ρ ^ N)))) = ∏ i, (X - C (x i)) := by
    refine Eq.trans (congrArg monicFamily ?_) (vieta e (f ∘ v) hc)
    funext i
    cases i using Fin.lastCases
    · rw [Fin.snoc_last,Function.comp_apply,prescribed_last]
    · rw [Fin.snoc_castSucc];rfl
  rw [topE_map] at hi
  obtain ⟨y,hy,h₀,h₁,hne,hprod,hr⟩ := path_product hn e _ hi (ρ ^ N).ne_zero x he
    π.symm a z ha hz haz
  let F := follow e l y hne Sum.inl
  have hit : AlgebraicIndependent ℂ (f ∘ topE d v) := by
    rw [topE_map]
    exact hi.comp (Fin.castLE (show d ≤ s+1 by omega)) (Fin.castLE_injective _)
  refine transfer e v p hp f g hit hd F
    (endpoint _ _ _ _ Sum.inl _ f (lifted (s+1) ρ) (fun _ => rfl) h₀)
    (endpoint _ _ _ _ Sum.inl _ g (lifted (s+1) ρ) (fun _ => rfl) h₁)
    (along _ _ _ _ Sum.inl hy) (e ∘ topE s (f ∘ v)) ?_
  intro u
  obtain ⟨r,hr⟩ := hr u
  refine product_prefix e _ hc _ r (e (algebraMap ℂ K ↑(ρ ^ N))) (Eq.trans ?_ hr)
  have hub := unscale_product e l ρ (y u) (hne u) ((hprod u).trans (scale_lifted e l ρ f))
  have hg := lifted_at ρ _ hub
  apply prod_congr rfl
  intro i _
  have hval : scale e l (push (F u) (lifted _ ρ i)) = y u i := by
    exact (congrArg (scale e l) (congrFun hg i)).trans (scale_unscale e l _ _)
  exact congrArg (fun z => X - C z)
    ((value_scaled e l hl false (F u) (lifted _ ρ i)).symm.trans
      (congrArg (value false N) hval))

end RPH.Ordered
