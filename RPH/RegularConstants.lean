module

public import RPH.CountableConstants
public import RPH.RootPresentation

@[expose] public section


/-! Descent of relative algebraic closedness from the complex torus to
a countable coefficient field. -/
noncomputable section
open IntermediateField MvPolynomial RPH.Constants
namespace RPH.RegularConstants
variable {s d : ℕ} {B A : Type} [Field B] [Field A]

def entry {Y : Fin d → A} [Algebra B A] (h : AlgebraicIndependent B Y) :
    Functions d B →+* A :=
  (algebraMap (adjoin B (Set.range Y)) A).comp h.aevalEquivField.toRingEquiv.toRingHom

theorem entry_pol {Y : Fin d → A} [Algebra B A] (h : AlgebraicIndependent B Y)
    (p : Params d B) : entry h (pol p) = aeval Y p :=
  h.aevalEquivField_algebraMap_apply_coe p

theorem entry_range {Y : Fin d → A} [Algebra B A] (h : AlgebraicIndependent B Y)
    (x : A) : x ∈ (entry h).range ↔ x ∈ adjoin B (Set.range Y) := by
  constructor
  · rintro ⟨u,rfl⟩
    exact (h.aevalEquivField u).property
  · intro hx
    obtain ⟨u,hu⟩ := h.aevalEquivField.surjective ⟨x,hx⟩
    exact ⟨u,congrArg Subtype.val hu⟩

theorem entry_change {Y : Fin d → Functions s B}
    (h : AlgebraicIndependent B Y) (ι : B →+* A)
    (ha : AlgebraicIndependent A (fun i => changeField s ι (Y i)))
    (v : Functions d B) :
    changeField s ι (entry h v) = entry ha (changeField d ι v) := by
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective (Params d B) v
  change changeField s ι (entry h (pol p / pol q)) = entry ha (changeField d ι (pol p / pol q))
  simp only [map_div₀,entry_pol,change_point,change_pol]

theorem descend_mem [Countable B] [CharZero B] (ι : B →+* ℂ)
    {Y : Fin d → Functions s B}
    (hy : AlgebraicIndependent ℂ (fun i => changeField s ι (Y i))) {x : Functions s B}
    (hx : changeField s ι x ∈ adjoin ℂ (Set.range fun i => changeField s ι (Y i))) :
    x ∈ adjoin B (Set.range Y) := by
  obtain ⟨v,hv⟩ := (entry_range hy _).mpr hx
  obtain ⟨p,q,hq,hp,hpq⟩ := Presentation.canonical v
  have he (σ : ℂ ≃+* ℂ) (hσ : ∀ a, σ (ι a) = ι a) :
      changeField d σ.toRingHom v = v := by
    have ht : (changeField s σ.toRingHom).comp (entry hy) = (entry hy).comp
        (changeField d σ.toRingHom) := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (Params d ℂ))
      apply RingHom.ext
      intro r
      change changeField s σ.toRingHom (entry hy (pol r)) =
        entry hy (changeField d σ.toRingHom (pol r))
      rw [entry_pol,change_point,change_pol,entry_pol]
      simp only [stable_after_change hσ]
    apply (entry hy).injective
    exact (DFunLike.congr_fun ht v).symm.trans (by rw [RingHom.comp_apply,hv,stable_after_change hσ])
  have hs (r : Params d ℂ) (hr : r = p ∨ r = q) (m : Fin d →₀ ℕ) : r.coeff m ∈ ι.range := by
    apply CountableConstants.fixed ι
    intro σ hσ
    obtain ⟨hp',hq'⟩ := hpq _ (he σ hσ)
    have hr' : MvPolynomial.map σ.toRingHom r = r := by rcases hr with rfl|rfl <;> assumption
    exact (coeff_map _ _ _).symm.trans (congrArg (fun u : Params d ℂ => u.coeff m) hr')
  obtain ⟨u,hu⟩ := Presentation.unmap_fraction ι hq hp (hs p (Or.inl rfl)) (hs q (Or.inr rfl))
  refine (entry_range (change_indep ι hy) x).mp ⟨u,(changeField s ι).injective ?_⟩
  rw [entry_change _ ι hy,hu,hv]

theorem regular [Countable B] [CharZero B] (ι : B →+* ℂ) (Y : Fin d → Functions s B)
    (hg : RegularMap (fun i => changeField s ι (Y i))) :
    AlgebraicIndependent B Y ∧
    ∀ x : Functions s B, IsAlgebraic (adjoin B (Set.range Y)) x → x ∈ adjoin B (Set.range Y) :=
  ⟨change_indep ι hg.1,fun _ hx => descend_mem ι hg.1 (hg.2 _ (change_algebraic ι Y hx))⟩

end RPH.RegularConstants
