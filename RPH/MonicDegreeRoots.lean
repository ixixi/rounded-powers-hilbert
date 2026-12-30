module

public import RPH.MonicDegree
public import RPH.Ordering

@[expose] public section


/-! Equivariant root transport for the very same monic model whose total
degree and heights are estimated in Section 7.2. -/
noncomputable section
open Polynomial RPH.Labels
open scoped Classical
namespace RPH.Ordering
variable {k D : ℕ} {K L : Type} [Field K] [Field L]

/-- The input roots belong to the original polynomial before dividing
by the pivot. Their labels are exactly those used for the resolvents. -/
theorem monic_roots {F : Family k K} (φ : Params k K →+* L)
    (hp : 1 ≤ F.natDegree) (hd : (F.map φ).natDegree = F.natDegree)
    (hs : (F.map φ).Separable) :
    ((normalized F).integralNormalization.map φ).Separable ∧
      ∃ e : RootSpace (F.map φ) ≃ RootSpace ((normalized F).integralNormalization.map φ),
        (∀ x, (e x).val = scaled (F.map φ) (φ (normalized F).leadingCoeff) x) ∧
        (∀ σ : Absolute L, ∀ x, e (rootAction _ σ x) = rootAction _ σ (e x)) := by
  have hn : F ≠ 0 := fun h => (Nat.ne_of_gt hp) (by rw [h,natDegree_zero])
  have hn' : normalized F ≠ 0 := smul_ne_zero (inv_ne_zero (pivot_ne hn)) hn
  have hp' : 1 ≤ (normalized F).natDegree := hp.trans_eq (Bounds.normalized_nat hn).symm
  let b := φ (MvPolynomial.C (pivot F)⁻¹)
  have hb : b ≠ 0 := (map_ne_zero (φ.comp MvPolynomial.C)).mpr (inv_ne_zero (pivot_ne hn))
  have he : (normalized F).map φ = C b * F.map φ := by
    rw [normalized,Bounds.scalar,Polynomial.map_mul,map_C]
  have hd' : ((normalized F).map φ).natDegree = (normalized F).natDegree := by
    rw [he,natDegree_C_mul hb,hd,Bounds.normalized_nat hn]
  have hl := (natDegree_map_eq_iff.mp hd').resolve_right (Nat.ne_of_gt hp')
  let Q := (normalized F).integralNormalization.map φ
  have hm := monic_integralNormalization hn'
  have hq : Q.natDegree = F.natDegree := by
    unfold Q
    rw [hm.natDegree_map,natDegree_integralNormalization,
      Bounds.normalized_nat hn]
  have hmem (x : RootSpace (F.map φ)) :
      scaled (F.map φ) (φ (normalized F).leadingCoeff) x ∈ Q.rootSet (AlgebraicClosure L) := by
    have hx : x.val ∈ ((normalized F).map φ).rootSet (AlgebraicClosure L) := by
      rw [he,mem_rootSet]
      obtain ⟨h₀,hx⟩ := mem_rootSet.mp x.property
      exact ⟨mul_ne_zero (C_ne_zero.mpr hb) h₀,by rw [_root_.map_mul,hx,mul_zero]⟩
    apply mem_rootSet.mpr
    refine ⟨(hm.map φ).ne_zero,?_⟩
    unfold Q
    rw [aeval_def,eval₂_map]
    exact scaled_eval φ hp' ⟨x.val,hx⟩
  let f : RootSpace (F.map φ) → RootSpace Q := fun x => ⟨_,hmem x⟩
  have hi : Function.Injective f := fun _ _ h =>
    scaled_inj _ hl (congrArg Subtype.val h)
  have hc : Fintype.card (RootSpace (F.map φ)) = Q.natDegree :=
    (card_rootSet_eq_natDegree hs (IsAlgClosed.splits _)).trans (hd.trans hq.symm)
  have hc' : Fintype.card (RootSpace Q) = Q.natDegree := by
    apply le_antisymm
    · simpa only [← Set.fintypeCard_eq_ncard] using ncard_rootSet_le Q (AlgebraicClosure L)
    · exact hc.symm.trans_le (Fintype.card_le_of_injective f hi)
  have hf := Fintype.bijective_iff_injective_and_card f |>.mpr ⟨hi,hc.trans hc'.symm⟩
  refine ⟨(card_rootSet_eq_natDegree_iff_of_splits (hm.map φ).ne_zero
    (IsAlgClosed.splits _)).mp hc', Equiv.ofBijective f hf,fun _ => rfl,?_⟩
  exact fun σ x => Subtype.ext (scaled_action _ _ σ x).symm

/-- Transport an arbitrary comparison back through two equivariant
bijections, using the inverse bijection on the special fiber. -/
theorem return_action {P P' : K[X]} {Q Q' : L[X]}
    (e : RootSpace P ≃ RootSpace P') (f : RootSpace Q ≃ RootSpace Q')
    (he : ∀ σ : Absolute K, ∀ x, e (rootAction _ σ x) = rootAction _ σ (e x))
    (hf : ∀ τ : Absolute L, ∀ y, f (rootAction _ τ y) = rootAction _ τ (f y))
    (h : SameAction P' Q') : SameAction P Q := by
  obtain ⟨v,h₁,h₂⟩ := h
  let u := (e.trans v).trans f.symm
  have hu (x) : f (u x) = v (e x) := f.apply_symm_apply _
  have step (σ : Absolute K) (τ : Absolute L)
      (hst : ∀ x, (v (rootAction _ σ x)).val = (rootAction _ τ (v x)).val)
      (x : RootSpace P) : (u (rootAction _ σ x)).val = (rootAction _ τ (u x)).val := by
    apply congrArg Subtype.val
    apply f.injective
    rw [hu,he,hf,hu]
    exact Subtype.ext (hst (e x))
  refine ⟨u,?_,?_⟩
  · intro σ
    obtain ⟨τ,hτ⟩ := h₁ σ
    exact ⟨τ,step σ τ hτ⟩
  · intro τ
    obtain ⟨σ,hσ⟩ := h₂ τ
    exact ⟨σ,step σ τ hσ⟩

/-- One integral normalization works at both points. The two scales are
the images of the leading coefficient *after* scalar normalization. -/
theorem monic_model {F : Family k K} {z : Fin k → ℤ}
    (hp : 1 ≤ F.natDegree) (hD : totalDegree F ≤ D) (hg : (generic F).Separable)
    (hd : (specialize F z).natDegree = F.natDegree) (hs : (specialize F z).Separable) :
    let M := (normalized F).integralNormalization
    M.Monic ∧ M.natDegree = F.natDegree ∧ totalDegree M ≤ F.natDegree * D ∧
    (generic M).Separable ∧ (specialize M z).Separable ∧
    ∃ (e : RootSpace (generic F) ≃ RootSpace (generic M))
      (f : RootSpace (specialize F z) ≃ RootSpace (specialize M z)),
      (∀ x, (e x).val = scaled (generic F) (genericScale F) x) ∧
      (∀ y, (f y).val = scaled (specialize F z) (specialScale F z) y) ∧
      (∀ σ : Absolute (Functions k K), ∀ x, e (rootAction _ σ x) = rootAction _ σ (e x)) ∧
      (∀ τ : Absolute K, ∀ y, f (rootAction _ τ y) = rootAction _ τ (f y)) ∧
      (SameAction (generic M) (specialize M z) → Preserved F z) := by
  have hn : F ≠ 0 := fun h => (Nat.ne_of_gt hp) (by rw [h,natDegree_zero])
  have hn' : normalized F ≠ 0 := smul_ne_zero (inv_ne_zero (pivot_ne hn)) hn
  obtain ⟨hg',e,he,he'⟩ := monic_roots (algebraMap _ (Functions k K)) hp (generic_degree F) hg
  obtain ⟨hs',f,hf,hf'⟩ := monic_roots (MvPolynomial.eval (fun i => (z i : K))) hp hd hs
  exact ⟨monic_integralNormalization hn',
    natDegree_integralNormalization.trans (Bounds.normalized_nat hn),Bounds.monic_degree hp hD,
    hg',hs',e,f,he,hf,he',hf',fun h => ⟨hd,hs,return_action e f he' hf' h⟩⟩

end RPH.Ordering
