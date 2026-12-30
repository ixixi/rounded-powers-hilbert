module

public import RPH.JointAction

@[expose] public section

/-! Faithful block representations on splitting fields. -/
noncomputable section
open Polynomial Equiv RPH.Groups
open scoped Classical
namespace RPH.Joint

variable {K L I : Type} [Field K] [Field L] [Fintype I]

local instance splitFact (P : K[X]) :
    Fact (P.map (algebraMap K (AlgebraicClosure K))).Splits := ⟨IsAlgClosed.splits _⟩

def restrict (P : K[X]) : Absolute K →* P.Gal := Gal.restrict P (AlgebraicClosure K)

theorem restrict_surj (P : K[X]) : Function.Surjective (restrict P) :=
  Gal.restrict_surjective P (AlgebraicClosure K)

theorem restrict_action (P : K[X]) (σ : Absolute K) :
    Gal.galActionHom P (AlgebraicClosure K) (restrict P σ) = rootAction P σ := by
  ext x
  exact Gal.galActionHom_restrict P (AlgebraicClosure K) σ x

theorem restrict_eq (P : K[X]) (σ τ : Absolute K) :
    restrict P σ = restrict P τ ↔ rootAction P σ = rootAction P τ := by
  rw [← restrict_action,← restrict_action,(Gal.galActionHom_injective _ _).eq_iff]

theorem image_card (P : K[X]) : (genericImage P).ncard = Nat.card P.Gal := by
  have he : genericImage P = Set.range (Gal.galActionHom P (AlgebraicClosure K)) := by
    ext p
    constructor
    · rintro ⟨σ,rfl⟩
      exact ⟨_,restrict_action P σ⟩
    · rintro ⟨g,rfl⟩
      obtain ⟨σ,rfl⟩ := restrict_surj P g
      exact ⟨σ,(restrict_action P σ).symm⟩
  rw [he,Set.ncard_range_of_injective (Gal.galActionHom_injective _ _)]

theorem same_order {P : K[X]} {Q : L[X]} (h : SameAction P Q) :
    Nat.card P.Gal = Nat.card Q.Gal := by
  obtain ⟨e,h₁,h₂⟩ := h
  have he : e.permCongr '' genericImage P = genericImage Q := by
    ext p
    constructor
    · rintro ⟨_,⟨σ,rfl⟩,rfl⟩
      obtain ⟨τ,hτ⟩ := h₁ σ
      refine ⟨τ,?_⟩
      apply Equiv.ext
      intro x
      obtain ⟨z,rfl⟩ := e.surjective x
      rw [Equiv.permCongr_apply,e.symm_apply_apply]
      exact Subtype.ext (hτ z).symm
    · rintro ⟨τ,rfl⟩
      obtain ⟨σ,hσ⟩ := h₂ τ
      refine ⟨_,⟨σ,rfl⟩,?_⟩
      apply Equiv.ext
      intro x
      obtain ⟨z,rfl⟩ := e.surjective x
      rw [Equiv.permCongr_apply,e.symm_apply_apply]
      exact Subtype.ext (hσ z)
  rw [← image_card,← image_card,← he,Set.ncard_image_of_injective _ e.permCongr.injective]

theorem representation (P : I → K[X]) (hp : ∀ i, P i ≠ 0) :
    ∃ g : (∏ i, P i).Gal →* ((i : I) → Perm (RootSpace (P i))),
      Function.Injective g ∧ ∀ σ, g (restrict (∏ i, P i) σ) = blocks P σ := by
  let f := restrict (∏ i, P i)
  have hf := restrict_surj (∏ i, P i)
  have he (σ τ) : blocks P σ = blocks P τ ↔ f σ = f τ :=
    (blocks_equal P hp σ τ).trans (restrict_eq _ _ _).symm
  have hker : f.ker ≤ (blocks P).ker := by
    intro σ h
    rw [MonoidHom.mem_ker,← map_one (blocks P),he,map_one]
    exact h
  let g := f.liftOfSurjective hf ⟨blocks P,hker⟩
  have hg (σ) : g (f σ) = blocks P σ := MonoidHom.liftOfRightInverse_comp_apply ..
  refine ⟨g,?_,hg⟩
  intro x y h
  obtain ⟨σ,rfl⟩ := hf x
  obtain ⟨τ,rfl⟩ := hf y
  exact (he σ τ).mp ((hg σ).symm.trans (h.trans (hg τ)))

theorem permCard (P : K[X]) (hs : P.Separable) :
    Nat.card (Perm (RootSpace P)) = P.natDegree.factorial := by
  rw [Nat.card_perm,Nat.card_eq_fintype_card,
    card_rootSet_eq_natDegree hs (IsAlgClosed.splits _)]

theorem factor_order (P : K[X]) (hs : P.Separable) (hf : Full P) :
    Module.finrank K P.SplittingField = P.natDegree.factorial := by
  have h : genericImage P = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    obtain ⟨σ,hσ⟩ := hf p
    exact ⟨σ,Equiv.ext (fun i => Subtype.ext (hσ i).symm)⟩
  rw [← Gal.card_of_separable hs,← image_card,h,Set.ncard_univ,permCard _ hs]

theorem block_card (P : I → K[X]) (d : I → ℕ)
    (hd : ∀ i, (P i).natDegree = d i) (hs : ∀ i, (P i).Separable) :
    Nat.card ((i : I) → Perm (RootSpace (P i))) = ∏ i, (d i).factorial := by
  rw [Nat.card_pi]
  exact Finset.prod_congr rfl (fun i _ => by rw [permCard _ (hs i),hd i])

theorem product_order (P : I → K[X]) (d : I → ℕ)
    (hd : ∀ i, (P i).natDegree = d i) (hs : ∀ i, (P i).Separable)
    (hf : Function.Surjective (blocks P)) :
    Nat.card (∏ i, P i).Gal = ∏ i, (d i).factorial := by
  obtain ⟨g,hi,hg⟩ := representation P fun i => (hs i).ne_zero
  have hb : Function.Bijective g := by
    refine ⟨hi,fun v => ?_⟩
    obtain ⟨σ,rfl⟩ := hf v
    exact ⟨_,hg σ⟩
  exact (Nat.card_congr (Equiv.ofBijective g hb)).trans (block_card P d hd hs)

end RPH.Joint
