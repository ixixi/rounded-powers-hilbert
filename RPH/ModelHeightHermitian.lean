module

public import RPH.ModelHeightFrame
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Basic.Real.Pointwise

@[expose] public section


/-! The maximum metric from generating sections. In an affine frame the
metric is computed by a finite maximum of regular coordinate functions. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open scoped Classical
namespace RPH.ModelHeight.Metric
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K I : Type} [Field K] [NumberField K] [Fintype I] [Nonempty I]
    {X : Scheme.{0}} {π : X ⟶ sp K} {L : X.Modules} (d : Metric π L)
    (s : I → Γ(d.m.ext,⊤))

def maximum (x : sp ℂ ⟶ X) : ℝ := ⨆ i, ‖d.complexSections s x i‖

def RegularRatios : Prop :=
  ∀ (U : X.Opens) (t : Γ(L,U)) (_ : ∀ z hz, Generates L t z hz)
    (R : Type) [CommRing R] (i : sp R ⟶ X) [IsOpenImmersion i] (hi : ∀ z, i z ∈ U),
    ∃ g : I → R, ∀ (p : R →+* ℂ) k, d.complexSections s (spMap p ≫ i) k =
      OAI.NumberTheory.Vojta.value d.b t (spMap p ≫ i) (hi _) * p (g k)

def GenericGeneration : Prop :=
  ∀ y : X, ∃ i, Generates L (restrictSection d.m (s i)) y (by simp)

variable (setup : Setup) (hs : d.GenericGeneration s) (hr : d.RegularRatios s)

omit [NumberField K] [Nonempty I] in
include setup hs in
theorem maximum_pos (x : sp ℂ ⟶ X) : 0 < d.maximum s x := by
  obtain ⟨i,h⟩ := hs (supp x)
  exact (norm_pos_iff.mpr ((setup.fibre d.b x).unit _ _ h).ne_zero).trans_le
    (Finite.le_ciSup (fun j => ‖d.complexSections s x j‖) i)

omit [NumberField K] [Fintype I] [Nonempty I] in
include setup in
theorem maximum_conj (x : sp ℂ ⟶ X) :
    d.maximum s (spMap (starRingEnd ℂ) ≫ x) = d.maximum s x := by
  apply iSup_congr
  intro k
  obtain ⟨_,h⟩ := (setup.fibre d.b x).natural (starRingEnd ℂ)
    (restrictSection d.m (s k)) (by simp)
  unfold complexSections
  rw [h]
  simp

theorem continuous_maximum {R : Type} [CommRing R] (g : I → R) :
    let : TopologicalSpace (R →+* ℂ) :=
      .induced (fun p => (p : R → ℂ)) inferInstance
    Continuous (fun p : R →+* ℂ => ⨆ i, ‖p (g i)‖) := by
  let : TopologicalSpace (R →+* ℂ) := .induced (fun p => (p : R → ℂ)) inferInstance
  have h : Continuous (fun p : R →+* ℂ => (p : R → ℂ)) := continuous_induced_dom
  have hc (i : I) : Continuous (fun p : R →+* ℂ => ‖p (g i)‖) :=
    ((continuous_apply (g i)).comp h).norm
  simpa only [Finset.sup'_univ_eq_ciSup] using
    Continuous.finset_sup'_apply (f := fun i (p : R →+* ℂ) => ‖p (g i)‖)
      Finset.univ_nonempty (fun i _ => hc i)

def supMetric (setup : Setup) (hs : d.GenericGeneration s) (hr : d.RegularRatios s) :
    Hermitian π d.b where
  scale x := (d.maximum s x)⁻¹
  pos x := inv_pos.mpr (d.maximum_pos s setup hs x)
  conj x := congrArg Inv.inv (d.maximum_conj s setup x)
  continuous U t ht R _ i _ hi σ := by
    let : TopologicalSpace (R →+* ℂ) := .induced (fun p => (p : R → ℂ)) inferInstance
    obtain ⟨g,hg⟩ := hr U t ht R i hi
    have hn (p : R →+* ℂ) : 0 < ‖OAI.NumberTheory.Vojta.value d.b t (spMap p ≫ i) (hi _)‖ :=
      norm_pos_iff.mpr ((setup.fibre d.b _).unit _ _ (ht _ _)).ne_zero
    have he (p : R →+* ℂ) : d.maximum s (spMap p ≫ i) =
        ‖OAI.NumberTheory.Vojta.value d.b t (spMap p ≫ i) (hi _)‖ * ⨆ k, ‖p (g k)‖ := by
      simp only [maximum,hg,norm_mul,Real.mul_iSup_of_nonneg (hn p).le]
    have hz (p : R →+* ℂ) : (⨆ k, ‖p (g k)‖) ≠ 0 := by
      intro hz
      have hp := d.maximum_pos s setup hs (spMap p ≫ i)
      rw [he,hz,mul_zero] at hp
      exact lt_irrefl _ hp
    refine ((continuous_maximum g).inv₀ hz).continuousOn.congr ?_
    intro p _
    change (d.maximum s (spMap p ≫ i))⁻¹ * ‖OAI.NumberTheory.Vojta.value d.b t (spMap p ≫ i) (hi _)‖ =
      (⨆ k, ‖p (g k)‖)⁻¹
    rw [he,mul_inv_rev,mul_assoc,inv_mul_cancel₀ (hn p).ne',mul_one]

def normalized (setup : Setup) (hs : d.GenericGeneration s) (hr : d.RegularRatios s) :
    Metric π L :=
  ⟨d.m,d.b,d.supMetric s setup hs hr⟩

omit [NumberField K] in
theorem normalized_lower (setup : Setup) (hs : d.GenericGeneration s) (hr : d.RegularRatios s) :
    (d.normalized s setup hs hr).lower s 1 := by
  intro x
  change 1 ≤ (d.maximum s x)⁻¹ * d.maximum s x
  rw [inv_mul_cancel₀ (d.maximum_pos s setup hs x).ne']

end RPH.ModelHeight.Metric
