module

public import RPH.SimplePrimePoleLocal
public import RPH.LogHorizontal

@[expose] public section


/-! If a reciprocal of a squarefree Laurent polynomial has a pole of
order at least two, its center has codimension at least two. The
corresponding change of parameters is the one for a contracted locus. -/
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
local notation "ι₀" => Slots α s l

set_option maxHeartbeats 1400000 in
theorem squarefree_parameters (G : R₀) (hG : Squarefree G)
    (hsurj : Function.Surjective (algebraMap (TorusField E s l) L))
    (δ : C) (hδ : δ ∈ maximalIdeal C)
    (hbad : (algebraMap R₀ L G)⁻¹ * algebraMap C L δ ∉ (algebraMap C L).range)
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
  have hZ (j) : affineIn E L (l := l) s j ∈ (algebraMap C L).range :=
    ⟨z j,(congrFun hz j).symm⟩
  let f := IsScalarTower.toAlgHom R₀ (TorusField E s l) L
  have : IsFractionRing R₀ L :=
    IsFractionRing.of_algEquiv (AlgEquiv.ofBijective f ⟨f.injective,hsurj⟩)
  obtain ⟨φ,hφ⟩ := lift_ring (algebraMap C L) (IsFractionRing.injective C L)
    (algebraMap R₀ L) (laurent_regular _ hE t ht hZ)
  let p := (maximalIdeal C).comap φ
  have hpG : G ∈ p := by
    by_contra h
    apply hbad
    refine (algebraMap C L).range.mul_mem ?_ ⟨δ,rfl⟩
    apply regular_at_center φ _ hφ (p := p) (fun _ hx => hx)
    refine ⟨G,h,1,?_⟩
    rw [mul_inv_cancel₀ (IsFractionRing.to_map_eq_zero_iff.not.mpr hG.ne_zero),map_one]
  have hn : p ≠ ⊥ := by
    rintro he
    exact hG.ne_zero (show G ∈ (⊥ : Ideal R₀) from he ▸ hpG)
  have h₁ : 1 ≤ p.height := by simpa [Order.one_le_iff_ne_zero] using hn
  have h₂ : p.height ≠ 1 := fun hp =>
    hbad (squarefree_center φ hφ p (fun _ => Iff.rfl) hp G hG hpG δ hδ)
  obtain ⟨g,hg,hg'⟩ := lift_to_stalk φ
  let A := Localization.AtPrime p
  let _ : Algebra A C := g.toAlgebra
  let _ : Algebra A L := ((algebraMap C L).comp g).toAlgebra
  have hl (r : R₀) : algebraMap A L (algebraMap R₀ A r) = algebraMap R₀ L r := by
    change algebraMap C L (g (algebraMap R₀ A r)) = _
    exact (congrArg _ (hg' r)).trans (hφ r)
  have : IsScalarTower R₀ A L := .of_algebraMap_eq fun r => (hl r).symm
  have : IsScalarTower E A L := .to₁₃₄ E R₀ A L
  have : IsScalarTower K A L := .to₁₃₄ K E A L
  have : IsScalarTower K A C := by
    refine IsScalarTower.of_algebraMap_eq fun r => IsFractionRing.injective C L ?_
    rw [← IsScalarTower.algebraMap_apply K C L]
    exact IsScalarTower.algebraMap_apply K A L r
  have : IsLocalHom (algebraMap A C) := hg
  have hi : Function.Injective (algebraMap A L) := by
    have := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl A L
    exact IsFractionRing.injective A L
  obtain ⟨hs,bx,hbx⟩ := target_basis p hu hi
  have eq : algebraMap A C ∘ target p u = coordinates x t z := by
    funext i
    apply IsFractionRing.injective C L
    change algebraMap A L (target p u i) = _
    rcases i with i|i|i
    · exact (IsScalarTower.algebraMap_apply E A L (u i)).symm.trans (congrFun hx i).symm
    · exact (hl (ordinary E s l (.inl i))).trans (congrFun ht i)
    · exact (hl (ordinary E s l (.inr i))).trans (congrFun hz i)
  rw [← eq]
  apply adapted_parameters _ bx hbx b
  · rw [IsLocalization.AtPrime.ringKrullDim_eq_height p]
    simpa using h₁
  · intro hd
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p] at hd
    exact (h₂ (by simpa using hd)).elim

end RPH.LogForm
