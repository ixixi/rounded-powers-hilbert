module

public import RPH.ModelHeightCoordinates
public import RPH.LiftCriterion
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

@[expose] public section


/-! An affine model of the given covering field can include any finite
family of functions. In particular it can include the pole, the coordinate
functions and all monomials needed for the charts. -/
noncomputable section
open RPH.Projection RPH.Series RPH.Laurent RPH.GenericLaurent
open scoped Classical nonZeroDivisors
namespace RPH.ModelHeight

variable {K E Ω I : Type} [Field K] [Field E] [Field Ω]

theorem finite_model (K : Type) [Field K] [Algebra K Ω] [Algebra.EssFiniteType K Ω]
    (s : Finset Ω) :
    ∃ R : Subalgebra K Ω, Algebra.FiniteType K R ∧ IsFractionRing R Ω ∧ ∀ x ∈ s, x ∈ R := by
  obtain ⟨g,hg⟩ := (Algebra.essFiniteType_iff K Ω).mp inferInstance
  let A := Algebra.adjoin K (↑(g ∪ s) : Set Ω)
  have hle : Algebra.adjoin K (↑g : Set Ω) ≤ A :=
    Algebra.adjoin_mono (by simp)
  have hf : Algebra.FiniteType K A := ⟨A.fg_top.mpr ⟨g ∪ s,rfl⟩⟩
  refine ⟨A,hf,?_,fun x hx => Algebra.subset_adjoin (Finset.mem_union_right _ hx)⟩
  apply IsFractionRing.of_field
  intro x
  obtain ⟨t,ht,hu,hxt⟩ := hg x
  exact ⟨⟨_,hle hxt⟩,⟨_,hle ht⟩,by change x = x * t / t; exact (mul_div_cancel_right₀ x hu.ne_zero).symm⟩

variable {s l : ℕ} [Algebra (RingOf E s l) Ω]
    [Algebra (TorusField E s l) Ω]
    [IsScalarTower (RingOf E s l) (TorusField E s l) Ω]
    [FiniteDimensional (TorusField E s l) Ω]
local notation "R₀" => RingOf E s l
local notation "T₀" => TorusField E s l
local notation "κ₀" => RingHom.comp (algebraMap R₀ Ω) (algebraMap E R₀)

theorem covering_field (ρ : K →+* E) (hρ : FiniteParameters ρ) :
    let _ := (RingHom.comp κ₀ ρ).toAlgebra
    Algebra.EssFiniteType K Ω := by
  intro _
  let _ := ρ.toAlgebra
  have hfg : Algebra.EssFiniteType K E := IntermediateField.fg_top_iff.mp hρ
  have := RPH.Power.finite_type E s l
  have : Algebra.EssFiniteType R₀ T₀ := .of_isLocalization _ R₀⁰
  have : Algebra.EssFiniteType E T₀ := .comp E R₀ T₀
  let _ := (κ₀).toAlgebra
  have ht : IsScalarTower E T₀ Ω := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    change algebraMap R₀ Ω (algebraMap E R₀ x) = _
    rw [IsScalarTower.algebraMap_apply R₀ T₀ Ω,← IsScalarTower.algebraMap_apply E R₀ T₀]
  have : Algebra.EssFiniteType E Ω := .comp E T₀ Ω
  have : IsScalarTower K E Ω := .of_algebraMap_eq' rfl
  exact .comp K E Ω

theorem covering_model (ρ : K →+* E) (hρ : FiniteParameters ρ) (η : Ω)
    (B : Finset (Fin s → ℤ)) (W : Finset Ω) :
    let _ := (RingHom.comp κ₀ ρ).toAlgebra
    ∃ (A : Subalgebra K Ω) (_ : Algebra.FiniteType K A) (_ : IsFractionRing A Ω)
      (u : Index s l → A) (tor : (Fin s → ℤ) → A) (ξ : A),
      (∀ j, ↑(u j) = algebraMap R₀ Ω (monomial E s l j)) ∧
      (∀ b ∈ B, ↑(tor b) = algebraMap R₀ Ω (torusMon E l b)) ∧ (ξ : Ω) = η ∧
      ∀ w ∈ W, w ∈ A := by
  intro _
  have := covering_field (s := s) (l := l) (Ω := Ω) ρ hρ
  let f := fun j => algebraMap R₀ Ω (monomial E s l j)
  let g := fun b => algebraMap R₀ Ω (torusMon E l b)
  let U := insert η (Finset.univ.image f ∪ B.image g)
  obtain ⟨A,hA,hF,hU⟩ := finite_model K (U ∪ W)
  have h (x) (hx : x ∈ insert η (Finset.univ.image f ∪ B.image g)) : x ∈ A :=
    hU x (Finset.mem_union_left _ hx)
  have ht (b) (hb : b ∈ B) : g b ∈ A :=
    h _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb)))
  refine ⟨A,hA,hF,fun j => ⟨f j,h _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_image_of_mem f (Finset.mem_univ j))))⟩,
    fun b => if hb : b ∈ B then ⟨g b,ht b hb⟩ else 0,
    ⟨η,h _ (Finset.mem_insert_self ..)⟩,fun _ => rfl,?_,rfl,fun x hx => hU x (Finset.mem_union_right _ hx)⟩
  intro b hb
  simp [hb,g]

end RPH.ModelHeight
