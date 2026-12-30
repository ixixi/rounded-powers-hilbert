module

public import RPH.JointImage
public import RPH.JointModel
public import Mathlib.FieldTheory.AbelRuffini

@[expose] public section


/-! From the full permutation action to irreducibility and Abel–Ruffini. -/
noncomputable section
open Polynomial Equiv RPH.Groups
open scoped Classical
namespace RPH.Radical

variable {K : Type} [Field K] {P : K[X]}

theorem irreducible_of_full (hm : P.Monic) (hd : 0 < P.natDegree)
    (hs : P.Separable) (hf : Full P) : Irreducible P := by
  have hc : Fintype.card (RootSpace P) = P.natDegree :=
    card_rootSet_eq_natDegree hs (IsAlgClosed.splits _)
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (hc.symm ▸ hd : 0 < Fintype.card (RootSpace P))
  have hi : IsIntegral K x.val := Algebra.IsIntegral.isIntegral _
  have hir := minpoly.irreducible hi
  have hmem (y : RootSpace P) : y.val ∈ (minpoly K x.val).rootSet (AlgebraicClosure K) := by
    obtain ⟨σ,hσ⟩ := hf (Equiv.swap x y)
    have h := hσ x
    rw [Equiv.swap_apply_left] at h
    rw [h]
    exact rootSet_mapsTo σ.toAlgHom
      (mem_rootSet.mpr ⟨hir.ne_zero,minpoly.aeval _ _⟩)
  let f : RootSpace P → RootSpace (minpoly K x.val) := fun y => ⟨_,hmem y⟩
  have hu : Function.Injective f := fun _ _ h => Subtype.ext (show _ = _ from congrArg (fun t : RootSpace (minpoly K x.val) => t.val) h)
  have h := Fintype.card_le_of_injective f hu
  have hl : Fintype.card (RootSpace (minpoly K x.val)) ≤ (minpoly K x.val).natDegree :=
    by simpa only [← Set.fintypeCard_eq_ncard] using ncard_rootSet_le (minpoly K x.val) (AlgebraicClosure K)
  rw [hc] at h
  rw [eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) hm
    (minpoly.dvd _ _ (aeval_eq_zero_of_mem_rootSet x.property)) (h.trans hl)]
  exact hir

theorem group_of_full {d : ℕ} (hd : P.natDegree = d)
    (hs : P.Separable) (hf : Full P) : Nonempty (P.Gal ≃* Perm (Fin d)) := by
  let : Fact ((P.map (algebraMap K (AlgebraicClosure K))).Splits) := ⟨IsAlgClosed.splits _⟩
  let e : RootSpace P ≃ Fin d := Fintype.equivFinOfCardEq
    ((card_rootSet_eq_natDegree hs (IsAlgClosed.splits _)).trans hd)
  have hb : Function.Bijective (Gal.galActionHom P (AlgebraicClosure K)) := by
    refine ⟨Gal.galActionHom_injective _ _,fun π => ?_⟩
    obtain ⟨σ,hσ⟩ := hf π
    exact ⟨Gal.restrict P _ σ,Equiv.ext fun x => Subtype.ext
      ((Gal.galActionHom_restrict _ _ _ _).trans (hσ x).symm)⟩
  exact ⟨(MulEquiv.ofBijective _ hb).trans e.permCongrHom⟩

theorem not_solvable (h : Nonempty (P.Gal ≃* Perm (Fin 5))) : ¬Group.IsSolvable P.Gal := by
  intro hs
  obtain ⟨e⟩ := h
  exact Perm.not_isSolvable_fin_5 (Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective)

/-- The unsolvability statement rules out each root separately. -/
def Quintic (p : ℚ[X]) : Prop :=
  Irreducible p ∧ Nonempty (p.Gal ≃* Perm (Fin 5)) ∧
  Module.finrank ℚ p.SplittingField = 120 ∧ ¬Group.IsSolvable p.Gal ∧
  ∀ z : ℂ, aeval z p = 0 → z ∉ solvableByRad ℚ ℂ

theorem quintic {v : Fin 5 → ℤ} (h : SymmetricGroup v) : Quintic (rationalFamily v) := by
  obtain ⟨hd,hs,hf⟩ := h
  have hi := irreducible_of_full (Joint.shape (by decide : 0 < 5) _).1
    (hd.symm ▸ (by decide : 0 < 5) : 0 < (rationalFamily v).natDegree) hs hf
  have hg := group_of_full hd hs hf
  have hn := not_solvable hg
  refine ⟨hi,hg,?_,hn,fun _ he hx => hn (isSolvable_gal_of_irreducible hx hi he)⟩
  rw [Joint.factor_order _ hs hf,hd]
  decide

end RPH.Radical
