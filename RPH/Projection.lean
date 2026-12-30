module

public import RPH.Shift

@[expose] public section


/-! Coordinate projections for the local difference space. -/
noncomputable section
open NumberField IsDedekindDomain Module
open scoped Classical
namespace RPH.Projection

variable {k d l : ℕ} {K : Type} [Field K] [NumberField K]

/-- For a finite growing chart we only need some finite growing chart
after conjugation, since every finite chart is zero. -/
theorem conjugate_chart (s : K →ₐ[ℚ] ℂ) (b : Fin k → K) (M c : ℕ)
    (σ : K ≃ₐ[ℚ] K) {x : K} {v : Place K} (hv : grows s v x) :
    ∃ w : Place K, grows s w (σ x) ∧ chart b M c w (σ x) = σ ∘ chart b M c v x := by
  cases v with
  | inl τ =>
    refine ⟨.inl (σ.symm.trans τ),?_,?_⟩
    · simpa [grows] using hv
    · funext i
      by_cases h : τ x = b i ^ M <;> simp [chart,h]
  | inr v =>
    have hn : ¬ IsIntegral ℤ (σ x) := by
      intro h
      have hx : IsIntegral ℤ x := by simpa using h.map σ.symm
      exact (not_lt_of_ge (v.valuation_le_one (K := K) (⟨x,hx⟩ : 𝓞 K))) hv
    obtain ⟨p,hp⟩ := growing_finite hn
    exact ⟨.inr p,hp,by funext i; simp [chart]⟩

theorem stable (s : K →ₐ[ℚ] ℂ) (b : Fin k → K) (M c : ℕ) (σ : K ≃ₐ[ℚ] K)
    {x : Fin k → K} (hx : x ∈ differences s b M c) :
    σ ∘ x ∈ differences s b M c := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a,v,w,hv,hw,rfl⟩ := hy
    obtain ⟨v',hv',ev⟩ := conjugate_chart s b M c σ hv
    obtain ⟨w',hw',ew⟩ := conjugate_chart s b M c σ hw
    apply Submodule.subset_span
    exact ⟨_,_,_,hv',hw',by rw [ev,ew]; funext i; simp⟩
  | zero => rw [show σ ∘ (0 : Fin k → K) = 0 by funext i; simp]; exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    convert Submodule.add_mem _ ha hb using 1
    funext i; simp
  | smul t a _ ha =>
    convert Submodule.smul_mem _ (σ t) ha using 1
    funext i; simp

omit [NumberField K] in
theorem sum_std (x : Fin k → K) : ∑ i, x i • Pi.single i (1:K) = x := by
  simpa [Pi.basisFun_apply] using (Pi.basisFun K (Fin k)).sum_repr x

omit [NumberField K] in
theorem expand (π : (Fin k → K) →ₗ[K] (Fin d → K)) (x : Fin k → K) (j : Fin d) :
    π x j = ∑ i, x i * π (Pi.single i 1) j := by
  conv_lhs => rw [← sum_std x]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem rational_commutes {π : (Fin k → K) →ₗ[K] (Fin d → K)}
    (hp : Frame.RationalProjection π) (σ : K ≃ₐ[ℚ] K) (x : Fin k → K) :
    π (σ ∘ x) = σ ∘ π x := by
  funext j
  rw [Function.comp_apply,expand π (σ ∘ x),expand π x, map_sum]
  simp only [Function.comp_apply,map_mul]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨q,hq⟩ := hp i j
  rw [hq,σ.commutes]

omit [NumberField K] in
theorem quotient_columns (W : Submodule K (Fin k → K)) :
    ∃ (d : ℕ) (π : (Fin k → K) →ₗ[K] (Fin d → K)) (e : Fin d → Fin k),
      Function.Injective e ∧ LinearMap.ker π = W ∧
      ∀ i, π (Pi.single (e i) 1) = Pi.single i 1 := by
  let b := Pi.basisFun K (Fin k)
  obtain ⟨I,t,ht,hsp,hi⟩ := exists_linearIndependent' K (W.mkQ ∘ b)
  let : Fintype I := Fintype.ofInjective t ht
  let d := Fintype.card I
  let e : Fin d → Fin k := t ∘ (Fintype.equivFin I).symm
  have h : Submodule.span K (Set.range ((W.mkQ ∘ b) ∘ e)) = ⊤ := by
    rw [show (W.mkQ ∘ ⇑b) ∘ e = ((W.mkQ ∘ ⇑b) ∘ t) ∘ (Fintype.equivFin I).symm from rfl,
      (Fintype.equivFin I).symm.surjective.range_comp,hsp,Set.range_comp,
      ← Submodule.map_span,Basis.span_eq,Submodule.map_top,
      LinearMap.range_eq_top.mpr W.mkQ_surjective]
  let B : Basis (Fin d) K ((Fin k → K) ⧸ W) := Basis.mk
    (hi.comp (Fintype.equivFin I).symm (Fintype.equivFin I).symm.injective) h.ge
  let π := B.equivFun.toLinearMap.comp W.mkQ
  refine ⟨d,π,e,ht.comp (Fintype.equivFin I).symm.injective,?_,?_⟩
  · ext x
    rw [LinearMap.mem_ker,show π x = B.equivFun (W.mkQ x) from rfl,
      EmbeddingLike.map_eq_zero_iff,← LinearMap.mem_ker,Submodule.ker_mkQ]
  · intro i
    have he : W.mkQ (Pi.single (e i) 1) = B i := by
      rw [show B = Basis.mk _ _ from rfl,Basis.mk_apply]
      simp only [Function.comp_apply,b,e,Pi.basisFun_apply]
    funext j
    change B.equivFun (W.mkQ _) j = _
    rw [he,Basis.equivFun_self,Pi.single_apply]
    simp [eq_comm]

omit [NumberField K] in
theorem normalized_surjective {π : (Fin k → K) →ₗ[K] (Fin d → K)} {e : Fin d → Fin k}
    (hn : ∀ i, π (Pi.single (e i) 1) = Pi.single i 1) (y : Fin d → K) :
    π (∑ i, y i • Pi.single (e i) 1) = y := by
  simp only [map_sum,map_smul,hn,sum_std]

theorem normalized_rational [IsGalois ℚ K] {W : Submodule K (Fin k → K)}
    (hw : ∀ (σ : K ≃ₐ[ℚ] K) (x : Fin k → K), x ∈ W → σ ∘ x ∈ W)
    {π : (Fin k → K) →ₗ[K] (Fin d → K)} {e : Fin d → Fin k}
    (hk : LinearMap.ker π = W) (hn : ∀ i, π (Pi.single (e i) 1) = Pi.single i 1) :
    Frame.RationalProjection π := by
  intro i j
  let x : Fin k → K := Pi.single i (1:K)
  have hfix (σ : K ≃ₐ[ℚ] K) : σ (π x j) = π x j := by
    have hm : x - ∑ t, π x t • Pi.single (e t) 1 ∈ W := by
      rw [← hk,LinearMap.mem_ker,map_sub,normalized_surjective hn,sub_self]
    have h := hw σ _ hm
    have he : σ ∘ (x - ∑ t, π x t • Pi.single (e t) 1) =
        x - ∑ t, σ (π x t) • Pi.single (e t) 1 := by
      funext k
      simp [x,Pi.single_apply,Finset.sum_apply,apply_ite σ]
    rw [he,← hk,LinearMap.mem_ker,map_sub,normalized_surjective hn (fun t => σ (π x t)),sub_eq_zero] at h
    exact (congrFun h j).symm
  obtain ⟨r,hr⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (π x j)).mpr hfix
  exact ⟨r,hr.symm⟩

structure Split (W : Submodule K (Fin k → K)) (d l : ℕ) where
  π : (Fin k → K) →ₗ[K] (Fin d → K)
  pick : Fin l → Fin k
  injections : Function.Injective pick
  kernel : LinearMap.ker π = W
  onto : Function.Surjective π
  rational : Frame.RationalProjection π
  pair : Function.Bijective (π.prod (LinearMap.funLeft K K pick))
  restrict : Function.Bijective ((LinearMap.funLeft K K pick).comp W.subtype)

theorem coordinates [IsGalois ℚ K] (W : Submodule K (Fin k → K))
    (hw : ∀ (σ : K ≃ₐ[ℚ] K) (x : Fin k → K), x ∈ W → σ ∘ x ∈ W) :
    ∃ d l, d + l = k ∧ Module.finrank K W = l ∧ Nonempty (Split W d l) := by
  obtain ⟨d,π,e,he,hk,hn⟩ := quotient_columns W
  let S := (Set.range e)ᶜ
  let l := Fintype.card ↥S
  let g := (Fintype.equivFin ↥S).symm
  let p := fun i : Fin l => (g i).val
  have hp : Function.Injective p := Subtype.val_injective.comp g.injective
  have hdis (i j) : p i ≠ e j := fun h => (g i).property ⟨j,h.symm⟩
  have hd : d+l=k := by
    have heq := Fintype.card_congr (Equiv.Set.sumCompl (Set.range e))
    rw [Fintype.card_sum,← Fintype.card_congr (Equiv.ofInjective e he),Fintype.card_fin,
      Fintype.card_fin] at heq
    exact heq
  let J := LinearMap.funLeft K K p
  have hsurj : Function.Surjective (π.prod J) := by
    rintro ⟨y,z⟩
    let x := Function.extend p z (fun _ => 0)
    let t := ∑ i, (y-π x) i • Pi.single (e i) (1:K)
    have ht : π t = y-π x := normalized_surjective hn _
    have hj : J t = 0 := by
      funext j
      change t (p j) = 0
      simp [t,Finset.sum_apply,hdis]
    have hx : J x = z := funext (hp.extend_apply z (fun _ => (0:K)))
    refine ⟨t+x,?_⟩
    exact Prod.ext (by change π (t+x) = y; rw [map_add,ht,sub_add_cancel])
      (by change J (t+x) = z; rw [map_add,hj,hx,zero_add])
  have hinj : Function.Injective (π.prod J) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Module.finrank_prod,hd])).mpr hsurj
  have hrest : Function.Bijective (J.comp W.subtype) := by
    constructor
    · intro x y h
      have he (z : W) : π z = 0 := LinearMap.mem_ker.mp (hk ▸ z.property)
      exact Subtype.ext (hinj (Prod.ext ((he x).trans (he y).symm) h))
    · intro z
      obtain ⟨x,hx⟩ := hsurj (0,z)
      have hπ : π x = 0 := congrArg Prod.fst hx
      exact ⟨⟨x,hk ▸ LinearMap.mem_ker.mpr hπ⟩,congrArg Prod.snd hx⟩
  refine ⟨d,l,hd,?_,⟨π,p,hp,hk,fun y => ⟨_,normalized_surjective hn y⟩,
    normalized_rational hw hk hn,⟨hinj,hsurj⟩,hrest⟩⟩
  simpa using (LinearEquiv.ofBijective _ hrest).finrank_eq

theorem rational_basis [IsGalois ℚ K] {W : Submodule K (Fin k → K)}
    (hw : ∀ (σ : K ≃ₐ[ℚ] K) (x : Fin k → K), x ∈ W → σ ∘ x ∈ W)
    (P : Split W d l) :
    ∃ b : Basis (Fin l) K W, ∀ i j, ∃ r : ℚ, (b i).val j = algebraMap ℚ K r := by
  let e := LinearEquiv.ofBijective _ P.restrict
  let b := (Pi.basisFun K (Fin l)).map e.symm
  have he (i : Fin l) : e (b i) = Pi.single i 1 := by simp [b,Pi.basisFun_apply]
  refine ⟨b,fun i j => ?_⟩
  have hfix (σ : K ≃ₐ[ℚ] K) : σ ((b i).val j) = (b i).val j := by
    let y : W := ⟨σ ∘ (b i).val,hw _ _ (b i).property⟩
    have h : e y = e (b i) := by
      change σ ∘ e (b i) = e (b i)
      rw [he]
      funext t
      simp [Pi.single_apply,apply_ite σ]
    exact congrArg (fun u : W => u.val j) (e.injective h)
  obtain ⟨r,hr⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).mpr hfix
  exact ⟨r,hr.symm⟩

theorem frame_coordinates {a : Fin k → ℝ} (f : Frame a K) (c : ℕ) :
    ∃ d l, d + l = k ∧ Module.finrank K (f.W c) = l ∧ Nonempty (Split (f.W c) d l) := by
  let := f.galois
  exact coordinates _ (fun σ _ h => stable _ _ _ _ σ h)

variable {a : Fin k → ℝ} (f : Frame a K)
  {π : (Fin k → K) →ₗ[K] (Fin d → K)} {c : ℕ}

/-- Extraneous support entries need not be Galois invariant.
Only the active summands are permuted. -/
def active (f : Frame a K) (π : (Fin k → K) →ₗ[K] (Fin d → K)) (c : ℕ) :=
  f.support.filter fun u => f.projected π c u ≠ 0

theorem active_conjugate (hk : LinearMap.ker π = f.W c)
    (hp : Frame.RationalProjection π) (σ : K ≃ₐ[ℚ] K)
    (u : Fin f.s → ℤ) (hu : u ∈ active f π c) :
    ∃ t ∈ active f π c, f.value t = σ (f.value u) ∧
      f.projected π c t = σ ∘ f.projected π c u := by
  have hn := (Finset.mem_filter.mp hu).2
  have h : ∃ v, grows f.incl v (f.value u) := by
    by_contra h
    exact hn (by simp [Frame.projected,h])
  obtain ⟨v,hv⟩ := h
  obtain ⟨w,hw,ew⟩ := conjugate_chart f.incl f.b f.M c σ hv
  have hx : ∃ t ∈ f.support, f.value t = σ (f.value u) := by
    rw [f.projected_eq π c hk u hv] at hn
    cases v with
    | inr p => exact (hn (map_zero π)).elim
    | inl τ =>
      have h : ∃ i, τ (f.value u) = f.b i ^ f.M := by
        by_contra! h
        have ez : chart f.b f.M c (.inl τ) (f.value u) = 0 := by
          funext i; simp [chart,h i]
        exact hn (ez ▸ map_zero π)
      obtain ⟨i,hi⟩ := h
      obtain ⟨t,ht,he⟩ := f.covers (τ.symm.trans σ) i
      exact ⟨t,ht,he.trans (by simp [← hi])⟩
  obtain ⟨t,ht,he⟩ := hx
  have et : f.projected π c t = σ ∘ f.projected π c u := by
    have hwt : grows f.incl w (f.value t) := he ▸ hw
    rw [f.projected_eq π c hk t hwt,he,ew,rational_commutes hp,f.projected_eq π c hk u hv]
  refine ⟨t,Finset.mem_filter.mpr ⟨ht,?_⟩,he,et⟩
  intro h0
  apply hn
  funext i
  apply σ.injective
  exact (congrFun (et.symm.trans h0) i).trans (map_zero σ).symm

theorem projected_active (π : (Fin k → K) →ₗ[K] (Fin d → K)) (c n : ℕ) (j : Fin d) :
    f.projectedValue π c n j =
      ∑ u ∈ active f π c, (f.value u)^n * f.projected π c u j := by
  simp only [Frame.projectedValue,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro u hu h
  have he : f.projected π c u = 0 := not_ne_iff.mp (fun hn => h (Finset.mem_filter.mpr ⟨hu,hn⟩))
  simp [he]

theorem projected_fixed (hk : LinearMap.ker π = f.W c) (hp : Frame.RationalProjection π)
    (n : ℕ) (j : Fin d) (σ : K ≃ₐ[ℚ] K) :
    σ (f.projectedValue π c n j) = f.projectedValue π c n j := by
  rw [projected_active,map_sum]
  choose g hg he hproj using active_conjugate f hk hp σ
  apply Finset.sum_bij g hg
  · intro u hu v hv h
    apply f.value_injective
    apply σ.injective
    rw [← he u hu,← he v hv,h]
  · intro v hv
    obtain ⟨u,hu,hx,_⟩ := active_conjugate f hk hp σ.symm v hv
    exact ⟨u,hu,f.value_injective (by rw [he,hx,σ.apply_symm_apply])⟩
  · intro u hu
    rw [he,hproj,map_mul,map_pow]
    rfl

theorem projected_rational (hk : LinearMap.ker π = f.W c) (hp : Frame.RationalProjection π)
    (n : ℕ) (j : Fin d) : ∃ q : ℚ, algebraMap ℚ K q = f.projectedValue π c n j := by
  let := f.galois
  exact (IsGalois.mem_range_algebraMap_iff_fixed _).mpr (projected_fixed f hk hp n j)

theorem shift_rational (hk : LinearMap.ker π = f.W c) (hp : Frame.RationalProjection π)
    (z : ℕ → Fin k → ℤ) (n : ℕ) (j : Fin d) : ∃ q : ℚ,
      algebraMap ℚ K q = f.shift π c z n j := by
  let := f.galois
  apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  let x := fun i => (z (f.M*n+c) i : K)
  have he : σ ∘ x = x := by funext i; simp [x]
  have h := rational_commutes hp σ x
  rw [he] at h
  rw [Frame.shift,Pi.sub_apply,map_sub,projected_fixed f hk hp n j σ]
  exact congrArg (· - f.projectedValue π c n j) (congrFun h.symm j)

def rationalShift (hk : LinearMap.ker π = f.W c) (hp : Frame.RationalProjection π)
    (z : ℕ → Fin k → ℤ) (n : ℕ) (j : Fin d) :=
  (shift_rational f hk hp z n j).choose

theorem rationalShift_eq (hk : LinearMap.ker π = f.W c) (hp : Frame.RationalProjection π)
    (z : ℕ → Fin k → ℤ) (n : ℕ) (j : Fin d) :
    algebraMap ℚ K (rationalShift f hk hp z n j) = f.shift π c z n j :=
  (shift_rational f hk hp z n j).choose_spec

end RPH.Projection
