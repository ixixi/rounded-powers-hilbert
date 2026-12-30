module

public import RPH.ConstantFields

@[expose] public section


/-! Descending a nonzero polynomial relation on a tuple of rational functions. -/
noncomputable section
open scoped Classical
open Polynomial IntermediateField
namespace RPH.Constants
variable {d s : ℕ} {K L : Type} [Field K] [Field L]

theorem unmap (ι : K →+* L) (p : Params s L)
    (h : ∀ i, p.coeff i ∈ ι.range) : ∃ q, MvPolynomial.map ι q = p := by
  apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
  intro a ha
  obtain ⟨i, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp ha
  exact h i

def equations (Y : Fin d → Functions s ℂ) (x : Functions s ℂ) :
    Submodule ℂ (Family d ℂ) where
  carrier := {F | F.eval₂ (MvPolynomial.aeval Y).toRingHom x = 0}
  zero_mem' := eval₂_zero _ _
  add_mem' hp hq := by simp only [Set.mem_ofPred_eq] at *; rw [eval₂_add, hp, hq, add_zero]
  smul_mem' a p hp := by
    simp only [Set.mem_ofPred_eq] at hp ⊢
    rw [← smul_one_smul (Params d ℂ) a p, eval₂_smul, hp, mul_zero]

def coordinateMap (d : ℕ) :
    Family d ℂ →ₗ[ℂ] ((Σ _ : ℕ, Fin d →₀ ℕ) → ℂ) where
  toFun F i := (F.coeff i.1).coeff i.2
  map_add' f g := by ext; simp
  map_smul' a f := by ext; simp

theorem index_mem (F : Family d ℂ) (i : Σ _ : ℕ, Fin d →₀ ℕ) :
    i ∈ coeffIndex F ↔ coordinateMap d F i ≠ 0 := by
  simp only [coeffIndex, Finset.mem_sigma, mem_support_iff, MvPolynomial.mem_support_iff]
  exact and_iff_right_of_imp fun h h' => h (by rw [h']; rfl)

theorem index_empty (F : Family d ℂ) (h : coeffIndex F = ∅) : F = 0 := by
  ext n u
  by_contra hn
  have he := (index_mem F ⟨n,u⟩).mpr (by simpa [coordinateMap] using hn)
  rw [h] at he
  exact Finset.notMem_empty _ he

theorem transfer_equation (ι : K →+* L) (Y : Fin d → Functions s K) (x : Functions s K)
    (F : Family d K) :
    (F.map (MvPolynomial.map ι)).eval₂
      (MvPolynomial.aeval (fun i => changeField s ι (Y i))).toRingHom
      (changeField s ι x) = changeField s ι (F.eval₂ (MvPolynomial.aeval Y).toRingHom x) := by
  rw [eval₂_map, hom_eval₂, show
    (MvPolynomial.aeval (fun i => changeField s ι (Y i)) : Params d L →ₐ[L] _).toRingHom.comp
      (MvPolynomial.map ι) = (changeField s ι).comp (MvPolynomial.aeval Y).toRingHom from
    RingHom.ext fun p => (change_point ι Y p).symm]

theorem relation_algebraic (Y : Fin d → Functions s K)
    (hy : AlgebraicIndependent K Y) {x : Functions s K}
    {F : Family d K} (hf : F ≠ 0)
    (he : F.eval₂ (MvPolynomial.aeval Y).toRingHom x = 0) :
    IsAlgebraic (adjoin K (Set.range Y)) x := by
  let T := adjoin K (Set.range Y)
  let g : Params d K →+* T :=
    hy.aevalEquivField.toRingEquiv.toRingHom.comp (algebraMap (Params d K) (Functions d K))
  have hg : Function.Injective g :=
    hy.aevalEquivField.injective.comp (IsFractionRing.injective _ _)
  refine ⟨F.map g, (Polynomial.map_ne_zero_iff hg).mpr hf, ?_⟩
  rw [aeval_def, eval₂_map, show (algebraMap T (Functions s K)).comp g =
    (MvPolynomial.aeval Y).toRingHom from
      RingHom.ext fun p => hy.aevalEquivField_algebraMap_apply_coe p]
  exact he

theorem stable_after_change {ι : K →+* ℂ} {σ : ℂ ≃+* ℂ}
    (h : ∀ a, σ (ι a) = ι a) (x : Functions s K) :
    changeField s σ.toRingHom (changeField s ι x) = changeField s ι x := by
  rw [change_comp, show σ.toRingHom.comp ι = ι from RingHom.ext h]

theorem descend_relation [NumberField K] (ι : K →+* ℂ)
    {Y : Fin d → Functions s K} (hy : AlgebraicIndependent K Y) {x : Functions s K}
    (h : ∃ F : Family d ℂ, F ≠ 0 ∧
      F.eval₂ (MvPolynomial.aeval (fun i => changeField s ι (Y i))).toRingHom (changeField s ι x) = 0) :
    IsAlgebraic (adjoin K (Set.range Y)) x := by
  let Z := fun i => changeField s ι (Y i)
  let U := equations Z (changeField s ι x)
  obtain ⟨F,hF,he⟩ := h
  have hU : ∃ P ∈ U, P ∉ (⊥ : Submodule ℂ (Family d ℂ)) := ⟨F,he,by simpa using hF⟩
  have hact (P : Family d ℂ) (hp : P ∈ U) (σ : ℂ ≃+* ℂ) (hσ : ∀ a, σ (ι a) = ι a) :
      ∃ Q ∈ U, ∀ i, coordinateMap d Q i = σ (coordinateMap d P i) := by
    refine ⟨P.map (MvPolynomial.map σ.toRingHom), ?_, fun i => ?_⟩
    · change P.eval₂ (MvPolynomial.aeval Z).toRingHom (changeField s ι x) = 0 at hp
      have ht := transfer_equation σ.toRingHom Z (changeField s ι x) P
      rw [hp, map_zero, stable_after_change hσ,
        show (fun i => changeField s σ.toRingHom (Z i)) = Z from
          funext fun i => stable_after_change hσ (Y i)] at ht
      exact ht
    · simp [coordinateMap, coeff_map, MvPolynomial.coeff_map]
  obtain ⟨G,hG,hne,hc⟩ := descend_vector ι (coordinateMap d) coeffIndex
    index_mem index_empty U ⊥ hact hU
  have hl : G ∈ Polynomial.lifts (MvPolynomial.map ι) :=
    (lifts_iff_coeff_lifts G).mpr fun n => unmap ι (G.coeff n) fun m => hc ⟨n,m⟩
  obtain ⟨P,rfl⟩ := hl
  apply relation_algebraic Y hy (F := P)
  · exact fun h => hne (by simp [h])
  · apply (changeField s ι).injective
    rw [map_zero, ← transfer_equation]
    exact hG

end RPH.Constants
