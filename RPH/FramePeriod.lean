module

public import RPH.FrameChoice
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Torsion

@[expose] public section


/-! The progression may use any positive multiple of the exponent
of the torsion, with the chosen period unchanged. -/
noncomputable section
open scoped Classical
open Multiplicative
namespace RPH.Frame

variable {K : Type} [Field K] [NumberField K] {k : ℕ}

theorem basis_at {G : Type} [CommGroup G] (H : Subgroup G) (h : H.FG)
    {M : ℕ} (hM : 0 < M) (he : Monoid.exponent (CommGroup.torsion H) ∣ M) :
    ∃ (s : ℕ) (g : Multiplicative (Fin s → ℤ) →* G),
      Function.Injective g ∧ g.range = H.map (powMonoidHom M) := by
  have : Group.FG H := (Group.fg_iff_subgroup_fg _).mpr h
  obtain ⟨I,J,fI,fJ,p,hp,e,⟨E⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod H
  let T := (i : I) → Multiplicative (ZMod (p i ^ e i))
  have hp' (i) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have hT : Finite T := by unfold T; infer_instance
  let F : Multiplicative (Fin (Fintype.card J) → ℤ) ≃* (J → Multiplicative ℤ) :=
    (MulEquiv.piMultiplicative _).trans
      (MulEquiv.arrowCongr (Fintype.equivFin J).symm (MulEquiv.refl _))
  let g := H.subtype.comp (E.symm.toMonoidHom.comp
    ((MonoidHom.inl _ T).comp ((powMonoidHom M).comp F.toMonoidHom)))
  have hg (x) : g x = (E.symm ((F x)^M,1) : H) := rfl
  refine ⟨_,g,?_,?_⟩
  · intro x y he
    rw [hg,hg] at he
    exact F.injective (pow_left_injective hM.ne'
      (congrArg Prod.fst (E.symm.injective (Subtype.val_injective he))))
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨E.symm (F x,1),(E.symm (F x,1)).property,?_⟩
    change ((E.symm (F x,1)) ^ M : H).val = _
    rw [← map_pow,Prod.pow_mk,one_pow,hg]
  · rintro ⟨y,hy,rfl⟩
    let z : H := ⟨y,hy⟩
    refine ⟨F.symm (E z).1,?_⟩
    rw [hg,F.apply_symm_apply]
    change (E.symm ((E z).1 ^ M,1)).val = (z ^ M).val
    apply congrArg Subtype.val
    apply E.injective
    rw [E.apply_symm_apply,map_pow]
    apply Prod.ext
    · rfl
    let t := (E z).2
    let w := E.symm (1,t)
    have ht : w ∈ CommGroup.torsion H := by
      apply (CommGroup.mem_torsion _).mpr
      apply isOfFinOrder_iff_pow_eq_one.mpr
      exact ⟨Nat.card T,Nat.card_pos,by
        rw [show w = E.symm (1,t) from rfl,← map_pow,Prod.pow_mk,one_pow,
          pow_card_eq_one']
        exact map_one _⟩
    have hw := Monoid.exponent_dvd_iff_forall_pow_eq_one.mp he ⟨w,ht⟩
    have h' : w^M = 1 := congrArg Subtype.val hw
    have hp := congrArg E h'
    rw [map_pow,map_one,show w = E.symm (1,t) from rfl,E.apply_symm_apply] at hp
    have hs := congrArg Prod.snd hp.symm
    exact hs

def initial (b : Fin k → K) (hn : ∀ i, b i ≠ 0) := Subgroup.closure (Set.range
  (fun t : (K ≃ₐ[ℚ] K) × Fin k =>
    Units.mk0 (t.1 (b t.2)) ((map_ne_zero_iff t.1 t.1.injective).mpr (hn _))))

theorem exists_at [IsGalois ℚ K] (s : K →ₐ[ℚ] ℂ) (a : Fin k → ℝ)
    (b : Fin k → K) (h : ∀ i, s (b i) = a i) (hn : ∀ i, b i ≠ 0)
    {M : ℕ} (hM : 0 < M) (he : Monoid.exponent (CommGroup.torsion (initial b hn)) ∣ M) :
    ∃ f : Frame a K, f.incl = s ∧ f.b = b ∧ f.M = M := by
  let A := fun t : (K ≃ₐ[ℚ] K) × Fin k =>
    Units.mk0 (t.1 (b t.2)) ((map_ne_zero_iff t.1 t.1.injective).mpr (hn _))
  let H := Subgroup.closure (Set.range A)
  have hH : H.FG := (Subgroup.fg_iff _).mpr ⟨_,rfl, Set.finite_range _⟩
  obtain ⟨r,g,hi,hg⟩ := basis_at H hH hM he
  unfold H at hg
  rw [MonoidHom.map_closure, ← Set.range_comp] at hg
  have hr : g.range = Subgroup.closure
      {x : Kˣ | ∃ (σ : K ≃ₐ[ℚ] K) (i : Fin k), (x : K) = σ (b i ^ M)} := by
    rw [hg]
    congr 1
    ext z
    constructor
    · rintro ⟨⟨σ,i⟩,rfl⟩
      exact ⟨σ,i,by simp [A]⟩
    · rintro ⟨σ,i,hz⟩
      exact ⟨(σ,i),Units.ext (by simp [A,hz])⟩
  have hc (t : (K ≃ₐ[ℚ] K) × Fin k) : ∃ u, (g (ofAdd u) : K) = t.1 (b t.2 ^ M) := by
    have ha : A t ^ M ∈ g.range := by
      rw [hg]; exact Subgroup.subset_closure ⟨t,rfl⟩
    obtain ⟨u,hu⟩ := ha
    exact ⟨u.toAdd,by simp [hu,A]⟩
  choose w hw using hc
  let f : Frame a K := {
    incl := s, b := b, lift := h, M := M, pos := hM, s := r, g := g, free := hi,
    generated := hr, support := Finset.univ.image w
    covers := fun σ i => ⟨w (σ,i), Finset.mem_image_of_mem _ (Finset.mem_univ _),hw (σ,i)⟩ }
  exact ⟨f,rfl,rfl,rfl⟩

end RPH.Frame
