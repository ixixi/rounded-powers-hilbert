module

public import RPH.LogAdapt
public import RPH.LogInterior
public import RPH.LogNormalize
public import RPH.LogRamified
public import RPH.LogTarget

@[expose] public section


/-! At a horizontal interior pole on a smooth model, the center on
the normalization supplies one ramified parameter or two parameters
vanishing along the same divisor. -/
noncomputable section
open Module IsLocalRing RPH.Series RPH.Laurent RPH.DivisorOrder
namespace RPH.LogForm
variable {K E L C α : Type} [Field K] [CharZero K] [Field E] [Field L]
    [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
    [Algebra K E] [Algebra K C] [Algebra K L] [Algebra C L] [IsFractionRing C L]
    [Algebra E L] [IsScalarTower K E L] [IsScalarTower K C L] {s l : ℕ}
    [Algebra (RingOf E s l) L] [IsScalarTower E (RingOf E s l) L]
    [Algebra (TorusField E s l) L] [IsScalarTower (RingOf E s l) (TorusField E s l) L]
    [FiniteDimensional (TorusField E s l) L] [Fintype α] [DecidableEq α]
local notation "R₀" => RingOf E s l
local notation "D₀" => integralClosure (RingOf E s l) L
local notation "ι₀" => Slots α s l

set_option maxHeartbeats 1400000 in
theorem interior_parameters (h : BranchPurity) (q : Ideal D₀) [q.IsPrime]
    (hq : q.height = 1) (hn : ¬ Algebra.IsEtaleAt R₀ q)
    (η : L) (hη : η ∉ (algebraMap C L).range)
    (hr : ∀ r : Ideal D₀, r.IsPrime → r.height = 1 → r ≠ q → LocalFraction r η)
    (hE : ∀ a, algebraMap E L a ∈ (algebraMap C L).range)
    (b : Basis ι₀ C (KaehlerDifferential K C)) (x : α → C) (t : Fin s → Cˣ) (z : Fin l → C)
    (u : α → E) (hu : IsTranscendenceBasis K u)
    (hx : algebraMap C L ∘ x = algebraMap E L ∘ u)
    (ht : torusIn E L l = fun i => algebraMap C L (t i))
    (hz : affineIn E L s = algebraMap C L ∘ z) :
    ∃ (v : ι₀ → C) (M : Matrix ι₀ ι₀ C), IsUnit M.det ∧
      jacobian b v = M * jacobian b (coordinates x t z) ∧
      ∃ π ∈ maximalIdeal C,
        (∃ (i : ι₀) (w : C) (e : ℕ), 1 < e ∧ v i = w * π ^ e) ∨
        (∃ i j, i ≠ j ∧ π ∣ v i ∧ π ∣ v j) := by
  have : CharZero E := charZero_of_injective_ringHom (algebraMap K E).injective
  have := regular_laurent E s l
  have := LaurentNormal.factorial E s l
  have := LaurentNormal.finite_closure (E := E) (s := s) (l := l) L
  have := faithful_normalization (E := E) (s := s) (l := l) L
  obtain ⟨hno,hint,hf⟩ := LaurentNormal.closure_normal (E := E) (s := s) (l := l) L
  have hZ (j) : affineIn E L (l := l) s j ∈ (algebraMap C L).range :=
    ⟨z j,(congrFun hz j).symm⟩
  obtain ⟨p,hp,h1,h2,ψ,hψ,hφ⟩ :=
    normalization_at_pole (laurent_regular _ hE t ht hZ) η hη q hr
  have he (h₁ : p.height = 1) : 1 < p.ramificationIdx R₀ := by
    rw [h2 h₁]
    exact index_gt_one L h q hq hn
  obtain ⟨h₁,hram⟩ := ramified_image R₀ p h1 he ψ
  let A := Localization.AtPrime (p.under R₀)
  let B := Localization.AtPrime p
  let _ := Localization.AtPrime.algebraOfLiesOver (p.under R₀) p
  let g : A →+* C := ψ.comp (algebraMap A B)
  let _ : Algebra A C := g.toAlgebra
  let _ : Algebra A L := ((algebraMap C L).comp g).toAlgebra
  have hl (r : R₀) : algebraMap A L (algebraMap R₀ A r) = algebraMap R₀ L r := by
    change algebraMap C L (ψ (algebraMap A B (algebraMap R₀ A r))) = _
    rw [← IsScalarTower.algebraMap_apply,hφ]
  have : IsScalarTower R₀ A L := .of_algebraMap_eq fun r => (hl r).symm
  have : IsScalarTower E A L := .to₁₃₄ E R₀ A L
  have : IsScalarTower K A L := .to₁₃₄ K E A L
  have : IsScalarTower K A C := by
    refine IsScalarTower.of_algebraMap_eq fun r => IsFractionRing.injective C L ?_
    rw [← IsScalarTower.algebraMap_apply K C L]
    exact IsScalarTower.algebraMap_apply K A L r
  have : IsLocalHom (algebraMap A B) := by
    rw [Localization.AtPrime.algebraMap_eq (p.under R₀) p]
    infer_instance
  have : IsLocalHom (algebraMap A C) := RingHom.isLocalHom_comp ψ (algebraMap A B)
  have hi : Function.Injective (algebraMap A L) := by
    have hi' : Function.Injective (algebraMap R₀ L) := by
      rw [IsScalarTower.algebraMap_eq R₀ (TorusField E s l) L]
      exact (algebraMap (TorusField E s l) L).injective.comp (IsFractionRing.injective _ _)
    rw [IsLocalization.injective_iff_map_algebraMap_eq (p.under R₀).primeCompl]
    intro a b
    exact ⟨congrArg _,fun h => congrArg _ (hi' (by rwa [hl,hl] at h))⟩
  obtain ⟨hs,bx,hbx⟩ := target_basis (p.under R₀) hu hi
  have eq : algebraMap A C ∘ target (p.under R₀) u = coordinates x t z := by
    funext i
    apply IsFractionRing.injective C L
    change algebraMap A L (target (p.under R₀) u i) = _
    rcases i with i|i|i
    · exact (IsScalarTower.algebraMap_apply E A L (u i)).symm.trans (congrFun hx i).symm
    · exact (hl (ordinary E s l (.inl i))).trans (congrFun ht i)
    · exact (hl (ordinary E s l (.inr i))).trans (congrFun hz i)
  rw [← eq]
  exact adapted_parameters _ bx hbx b h₁ hram

end RPH.LogForm
