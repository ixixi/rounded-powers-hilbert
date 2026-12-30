module

public import RPH.LogGeneric
public import RPH.LogTranslation
public import RPH.SplitPower
public import RPH.WeightedTranslation

@[expose] public section


/-! Generic nonvanishing on the finite Laurent extensions in the pole bound. -/
noncomputable section
namespace RPH.LogForm
open RPH.Series RPH.GenericLaurent RPH.Laurent RPH.LaurentNormal RPH.WeightedTranslation Module
variable {K E L α : Type} [Field K] [Field E] [Field L] {s l : ℕ}

theorem polynomial_basis (E : Type) [Field E] (s l : ℕ) :
    IsTranscendenceBasis E
      (Sum.elim (fun i => torusMon E (s := s) l (Pi.single i 1)) (affineMon E s (l := l))) := by
  let _ := (embed E s l).toAlgebra
  have := localization E s l
  have := IsLocalization.isAlgebraic (RingOf E s l) (inverted E s l)
  have : FaithfulSMul (Pol E s l) (RingOf E s l) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (embed_inj E s l)
  have : IsScalarTower E (Pol E s l) (RingOf E s l) := by
    apply IsScalarTower.of_algebraMap_eq
    intro e
    change _ = AddMonoidAlgebra.mapDomain (shift s l) (AddMonoidAlgebra.single 0 e)
    rw [AddMonoidAlgebra.mapDomain_single,map_zero]
    rfl
  have h := (IsTranscendenceBasis.mvPolynomial (Fin s ⊕ Fin l) E).algebraMap_comp
    (A := RingOf E s l)
  convert h using 1
  funext i
  cases i with
  | inl j => exact (RPH.Splitting.embed_torus E l j).symm
  | inr j => exact (RPH.Splitting.embed_affine E s j).symm

variable [Algebra (RingOf E s l) L]

def characterIn (E : Type) [Field E] (L : Type) [Field L] (l : ℕ)
    [Algebra (RingOf E s l) L] (b : Fin s → ℤ) : L := algebraMap (RingOf E s l) L (torusMon E l b)

def torusIn (E : Type) [Field E] (L : Type) [Field L] (l : ℕ)
    [Algebra (RingOf E s l) L] (i : Fin s) : L := characterIn E L l (Pi.single i 1 : Fin s → ℤ)

def affineIn (E : Type) [Field E] (L : Type) [Field L] (s : ℕ)
    [Algebra (RingOf E s l) L] (i : Fin l) : L := algebraMap (RingOf E s l) L (affineMon E s i)

theorem character_zero : characterIn E L l (0 : Fin s → ℤ) = 1 := by
  rw [characterIn,torus_zero,map_one]

theorem character_mul (a b : Fin s → ℤ) :
    characterIn E L l (a+b) = characterIn E L l a * characterIn E L l b := by
  rw [characterIn,torus_mul,map_mul]; rfl

variable [Algebra (TorusField E s l) L] [IsScalarTower (RingOf E s l) (TorusField E s l) L]
    [FiniteDimensional (TorusField E s l) L]
    [Algebra E L] [IsScalarTower E (RingOf E s l) L]
    [Algebra K E] [Algebra K L] [IsScalarTower K E L]

set_option maxHeartbeats 600000 in
theorem laurent_basis {u : α → E} (hu : IsTranscendenceBasis K u) :
    IsTranscendenceBasis K
      (Sum.elim (algebraMap E L ∘ u) (Sum.elim (torusIn E L (s := s) l) (affineIn E L (l := l) s))) := by
  have : Algebra.IsAlgebraic (RingOf E s l) (TorusField E s l) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (RingOf E s l))
  have : Algebra.IsAlgebraic (RingOf E s l) L := .trans _ (TorusField E s l) _
  have : FaithfulSMul (RingOf E s l) L := by
    apply (faithfulSMul_iff_algebraMap_injective _ _).mpr
    rw [IsScalarTower.algebraMap_eq (RingOf E s l) (TorusField E s l) L]
    exact (algebraMap (TorusField E s l) L).injective.comp (IsFractionRing.injective _ _)
  have h := hu.sumElim_comp ((polynomial_basis E s l).algebraMap_comp (A := L))
  apply (isTranscendenceBasis_equiv' (Equiv.sumComm α (Fin s ⊕ Fin l)) (f :=
    Sum.elim (algebraMap (RingOf E s l) L ∘ Sum.elim (fun i => torusMon E (s := s) l (Pi.single i 1))
      (affineMon E s (l := l))) (algebraMap E L ∘ u)) ?_).mpr h
  funext i
  rcases i with i|i|i <;> rfl

theorem laurent_nonzero [Fintype α] [DecidableEq α] [CharZero K]
    (b : Basis (Slots α s l) L (KaehlerDifferential K L))
    {u : α → E} (hu : IsTranscendenceBasis K u) {c : L} (hc : c ≠ 0) :
    c * (topMatrix (dualDeriv b) (row (dualDeriv b) ∘ (algebraMap E L ∘ u))
      (torusIn E L (s := s) l) (affineIn E L (l := l) s)).det ≠ 0 :=
  generic_nonzero b _ _ _ (laurent_basis hu)
    (fun i => torus_ne_zero (characterIn E L l) character_zero character_mul (Pi.single i 1)) hc

end RPH.LogForm
