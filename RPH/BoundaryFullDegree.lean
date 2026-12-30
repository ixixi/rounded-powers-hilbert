module

public import RPH.BoundaryFullRelations
public import RPH.BoundaryDegree
public import Mathlib.FieldTheory.PrimitiveElement

@[expose] public section


/-! The degree of a dominant map of the full dimension over the
splitting field agrees with its degree over the complex numbers. -/
noncomputable section
open scoped Classical
open Polynomial IntermediateField RPH.Constants
namespace RPH.BoundaryFull
variable {s d : ℕ} {K : Type} [Field K]

theorem finite_over_image (Y : Fin d → Functions s K)
    (h : AlgebraicIndependent K Y) (hs : s ≤ d) :
    FiniteDimensional (adjoin K (Set.range Y)) (Functions s K) := by
  have htr : Algebra.trdeg K (Functions s K) ≤ Cardinal.mk (Fin d) := by
    let : Algebra.IsAlgebraic (Params s K) (Functions s K) :=
      IsLocalization.isAlgebraic _ (nonZeroDivisors (Params s K))
    have hb := (IsTranscendenceBasis.mvPolynomial (Fin s) K).algebraMap_comp
      (A := Functions s K)
    rw [← hb.cardinalMk_eq_trdeg,Cardinal.mk_fin,Cardinal.mk_fin]
    exact_mod_cast hs
  have ha := (h.isTranscendenceBasis_of_trdeg_le_of_finite htr).isAlgebraic_field
  let B := adjoin K (Set.range Y)
  let u := fun i : Fin s => pol (MvPolynomial.X i : Params s K)
  let T := adjoin B (Set.range u)
  have : FiniteDimensional B T :=
    IntermediateField.finiteDimensional_adjoin (fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic x (R := B)).isIntegral)
  have hpol (p : Params s K) : pol p ∈ T := by
    induction p using MvPolynomial.induction_on with
    | C a => exact T.algebraMap_mem (algebraMap K B a)
    | add p q h₁ h₂ => unfold pol at *; rw [map_add]; exact T.add_mem h₁ h₂
    | mul_X p i h =>
      unfold pol at *
      rw [map_mul]
      exact T.mul_mem h (subset_adjoin _ _ (Set.mem_range_self i))
  have hsurj : Function.Surjective T.val.toLinearMap := by
    intro x
    obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective (Params s K) x
    exact ⟨⟨_,T.div_mem (hpol p) (hpol q)⟩,rfl⟩
  exact Module.Finite.of_surjective T.val.toLinearMap hsurj

theorem generator_change (ι : K →+* ℂ) (Y : Fin d → Functions s K)
    {x : Functions s K} (hx : (adjoin K (Set.range Y))⟮x⟯ = ⊤) :
    (adjoin ℂ (Set.range fun i => changeField s ι (Y i)))⟮changeField s ι x⟯ = ⊤ := by
  let A := adjoin K (Set.range Y)
  let B := adjoin ℂ (Set.range fun i => changeField s ι (Y i))
  let T := B⟮changeField s ι x⟯
  have inc (v : Functions s K) : changeField s ι v ∈ T := by
    have hv : v ∈ A⟮x⟯ := by rw [show A⟮x⟯ = ⊤ from hx]; exact mem_top
    induction hv using IntermediateField.adjoin_induction with
    | mem u hu =>
      obtain rfl : u = x := Set.mem_singleton_iff.mp hu
      exact mem_adjoin_simple_self B _
    | algebraMap a =>
      exact T.algebraMap_mem ⟨_,change_adjoin ι Y a.property⟩
    | add p q _ _ ih jh => rw [map_add]; exact T.add_mem ih jh
    | mul p q _ _ ih jh => rw [map_mul]; exact T.mul_mem ih jh
    | inv p _ ih => rw [map_inv₀]; exact T.inv_mem ih
  apply top_unique
  intro z _
  apply Coordinate.contains_all (T.restrictScalars ℂ) _ z
  intro i
  have hi := inc (pol (MvPolynomial.X i))
  rw [change_pol,MvPolynomial.map_X] at hi
  exact hi

variable [NumberField K]

theorem minpoly_degree_change (ι : K →+* ℂ) {Y : Fin d → Functions s K}
    (hc : AlgebraicIndependent ℂ (fun i => changeField s ι (Y i)))
    (x : Functions s K) (hx : IsIntegral (adjoin K (Set.range Y)) x)
    (hx' : IsIntegral (adjoin ℂ (Set.range fun i => changeField s ι (Y i))) (changeField s ι x)) :
    (minpoly (adjoin K (Set.range Y)) x).natDegree =
      (minpoly (adjoin ℂ (Set.range fun i => changeField s ι (Y i))) (changeField s ι x)).natDegree := by
  have hi := change_indep ι hc
  apply le_antisymm
  · obtain ⟨F,hF,hd,he⟩ := minimal_equation hc hx'
    obtain ⟨P,hp,hdeg,hx⟩ := descend_degree ι Y x F hF he
    exact (minimal_degree hi x P hp hx).trans (hdeg.trans hd.le)
  · obtain ⟨P,hp,hd,he⟩ := minimal_equation hi hx
    have hn := (Polynomial.map_ne_zero_iff (MvPolynomial.map_injective (σ := Fin d) ι ι.injective)).mpr hp
    have hv := transfer_equation ι Y x P
    rw [he,map_zero] at hv
    exact (minimal_degree hc _ _ hn hv).trans (natDegree_map_le.trans hd.le)

theorem degree_change (ι : K →+* ℂ) {Y : Fin d → Functions s K}
    (hc : AlgebraicIndependent ℂ (fun i => changeField s ι (Y i))) (hs : s ≤ d) :
    Module.finrank (adjoin K (Set.range Y)) (Functions s K) =
      Module.finrank (adjoin ℂ (Set.range fun i => changeField s ι (Y i))) (Functions s ℂ) := by
  let A := adjoin K (Set.range Y)
  let B := adjoin ℂ (Set.range fun i => changeField s ι (Y i))
  have : FiniteDimensional A (Functions s K) := finite_over_image Y (change_indep ι hc) hs
  have : FiniteDimensional B (Functions s ℂ) := finite_over_image _ hc hs
  obtain ⟨x,hx⟩ := Field.exists_primitive_element A (Functions s K)
  have hx' := generator_change ι Y hx
  exact ((Field.primitive_element_iff_minpoly_natDegree_eq A x).mp hx).symm.trans
    ((minpoly_degree_change ι hc x (Algebra.IsIntegral.isIntegral _) (Algebra.IsIntegral.isIntegral _)).trans
      ((Field.primitive_element_iff_minpoly_natDegree_eq B _).mp hx'))

end RPH.BoundaryFull
