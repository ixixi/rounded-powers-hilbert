module

public import RPH.LogTower
public import RPH.LogLaurent
public import RPH.LogCotangent

@[expose] public section


/-! The actual target stalk is a localization of a polynomial algebra
over the parameter field. Its ordinary differential basis is given by
the base coordinates, torus characters, and affine coordinates. -/
noncomputable section
open Module KaehlerDifferential RPH.Series RPH.GenericLaurent RPH.Laurent RPH.LaurentNormal
namespace RPH.LogForm
variable {K E L α : Type} [Field K] [CharZero K] [Field E] [Field L] {s l : ℕ}
    [Algebra K E] (p : Ideal (RingOf E s l)) [p.IsPrime]
local notation "R₀" => RingOf E s l
local notation "P₀" => Pol E s l
local notation "A₀" => Localization.AtPrime p
local notation "β₀" => Fin s ⊕ Fin l

def ordinary (E : Type) [Field E] (s l : ℕ) : (Fin s ⊕ Fin l) → RingOf E s l :=
  Sum.elim (fun i => torusMon E l (Pi.single i 1)) (affineMon E s)

theorem relative_target :
    Algebra.FormallySmooth E A₀ ∧
    ∃ b : Basis β₀ A₀ (KaehlerDifferential E A₀),
      ∀ i, b i = D E A₀ (algebraMap R₀ A₀ (ordinary E s l i)) := by
  let _ := (embed E s l).toAlgebra
  have := localization E s l
  have : IsScalarTower E P₀ R₀ := by
    apply IsScalarTower.of_algebraMap_eq
    intro e
    change _ = AddMonoidAlgebra.mapDomain (shift s l) (AddMonoidAlgebra.single 0 e)
    rw [AddMonoidAlgebra.mapDomain_single,map_zero]
    rfl
  have : IsScalarTower E P₀ A₀ := .to₁₂₄ E P₀ R₀ A₀
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := R₀) (inverted E s l)
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := A₀) p.primeCompl
  have := Algebra.FormallyEtale.comp P₀ R₀ A₀
  let b := (mvPolynomialBasis E β₀).baseChange A₀
  refine ⟨Algebra.FormallySmooth.comp E P₀ A₀,
    b.map (tensorKaehlerEquivOfFormallyEtale E P₀ A₀),?_⟩
  intro i
  have he : ordinary E s l i = algebraMap P₀ R₀ (MvPolynomial.X i) := by
    cases i with
    | inl j => exact (RPH.Splitting.embed_torus E l j).symm
    | inr j => exact (RPH.Splitting.embed_affine E s j).symm
  rw [Basis.map_apply,← LinearEquiv.eq_symm_apply,he,← IsScalarTower.algebraMap_apply,
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  simp [b,Basis.baseChange_apply,mvPolynomialBasis_apply]

variable
    [Algebra (RingOf E s l) L] [Algebra (TorusField E s l) L] [IsScalarTower (RingOf E s l) (TorusField E s l) L]
    [FiniteDimensional (TorusField E s l) L]
    [Algebra E L] [IsScalarTower E (RingOf E s l) L] [Algebra K L] [IsScalarTower K E L]
    [Algebra (Localization.AtPrime p) L] [IsScalarTower (RingOf E s l) (Localization.AtPrime p) L]

def target (x : α → E) : Slots α s l → A₀ :=
  Sum.elim (algebraMap E A₀ ∘ x) (algebraMap R₀ A₀ ∘ ordinary E s l)

set_option maxHeartbeats 600000 in
theorem target_basis [Fintype α] {x : α → E} (hx : IsTranscendenceBasis K x)
    (hi : Function.Injective (algebraMap A₀ L)) :
    Algebra.FormallySmooth K A₀ ∧
    ∃ b : Basis (Slots α s l) A₀ (KaehlerDifferential K A₀),
      ∀ i, b i = D K A₀ (target p x i) := by
  obtain ⟨hs,b,hb⟩ := relative_target p
  have := field_smooth K E
  have : IsScalarTower E A₀ L := .to₁₃₄ E R₀ A₀ L
  have : IsScalarTower K A₀ L := .to₁₃₄ K E A₀ L
  refine ⟨Algebra.FormallySmooth.comp K E A₀, basis_from_generic _ (tower_span hx
    (y := algebraMap R₀ A₀ ∘ ordinary E s l) b hb) hi ?_⟩
  have he : algebraMap A₀ L ∘ target p x =
      Sum.elim (algebraMap E L ∘ x) (Sum.elim (torusIn E L l) (affineIn E L s)) := by
    funext i
    cases i with
    | inl i => exact (IsScalarTower.algebraMap_apply E A₀ L (x i)).symm
    | inr i =>
      change algebraMap A₀ L (algebraMap R₀ A₀ (ordinary E s l i)) = _
      rw [← IsScalarTower.algebraMap_apply]
      cases i <;> rfl
  rw [he]
  exact laurent_basis hx

end RPH.LogForm
