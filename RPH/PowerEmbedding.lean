module

public import RPH.LocalPower
public import RPH.GenericImage

@[expose] public section


noncomputable section
open Filter NumberField Module RPH.Projection RPH.Moving RPH.GenericBasis
open RPH.GenericWeights RPH.GenericJet RPH.GenericLinear RPH.GenericPositive
open RPH.GenericBox RPH.GenericTranslation
open scoped Classical
namespace RPH.GenericImage
variable {k s l p c d : ℕ} {L B : ℤ} {K E F A : Type} [Field E] [CommRing F] [Algebra E F]

variable [Field K] [NumberField K] {a : Fin k → ℝ} (f : Frame a K)

theorem real_embedding {σ τ : K ≃ₐ[ℚ] K}
    (h : placeOf f.localFrame (.inl σ) = placeOf f.localFrame (.inl τ)) (i : Fin k) (n : ℕ) (x : K) :
    σ x = f.b i ^ n ↔ τ x = f.b i ^ n := by
  let φ := f.incl.toRingHom.comp σ.toRingEquiv.toRingHom
  let ψ := f.incl.toRingHom.comp τ.toRingEquiv.toRingHom
  have hh : InfinitePlace.mk φ = InfinitePlace.mk ψ := Subtype.ext h
  have hσ : σ x = f.b i ^ n ↔ φ x = (a i : ℂ)^n := by
    rw [← f.lift i,← map_pow]
    exact (f.incl.injective.eq_iff).symm
  have hτ : τ x = f.b i ^ n ↔ ψ x = (a i : ℂ)^n := by
    rw [← f.lift i,← map_pow]
    exact (f.incl.injective.eq_iff).symm
  rw [hσ,hτ]
  rcases InfinitePlace.mk_eq_iff.mp hh with e|e
  · rw [e]
  · rw [← e]
    change φ x = _ ↔ star (φ x) = _
    simpa using (star_injective.eq_iff (a := φ x) (b := (a i : ℂ)^n)).symm

end RPH.GenericImage
