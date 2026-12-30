module

public import RPH.RootFactor
public import RPH.RationalGerms

@[expose] public section


/-! An irreducible component of a pullback receives a lift in the ring
of germs after taking an actual subsequence. -/
noncomputable section
open Filter Polynomial RPH.Parameters RPH.GenericGerms
open scoped Classical
namespace RPH.Series
variable {k : ℕ} {K E L A : Type} [Field K] [Field E] [Field L] [CommRing A] [IsDomain A]

def baseMap (χ : Params k E →+* A) (hi : Function.Injective χ) :
    Functions k E →+* FractionRing A :=
  IsFractionRing.lift (g := (algebraMap A (FractionRing A)).comp χ)
    ((IsFractionRing.injective _ _).comp hi)

def observed (ψ : A →+* Sequences K) (hu : ∀ v, v ≠ 0 → IsUnit (ψ v)) :
    FractionRing A →+* Sequences K :=
  IsLocalization.lift (fun v : nonZeroDivisors A => hu v.val (nonZeroDivisors.ne_zero v.property))

theorem lifted_component (σ : L →+* K) (φ : E →+* Sequences L)
    {z : ℕ → Fin k → ℤ} (hz : dominates φ z)
    (χ : Params k E →+* A) (hi : Function.Injective χ)
    (ψ : A →+* Sequences K) (hu : ∀ v, v ≠ 0 → IsUnit (ψ v))
    (hc : ∀ p, point σ (zEval φ z p) = ψ (χ p))
    {F : Family k E} (hF : generic F ≠ 0)
    {Q : ℕ → Family k L} (hQ : represents φ F Q) {y : ℕ → L}
    (hy : ∀ᶠ n in atTop, (specialize (Q n) (z n)).IsRoot (y n)) :
    ∃ P : (FractionRing A)[X], P ∣ (generic F).map (baseMap χ hi) ∧ Irreducible P ∧
    ∃ r : ℕ → ℕ, ∃ hr : StrictMono r, ∃ τ : AdjoinRoot P →+* Sequences K,
      τ.comp (AdjoinRoot.of P) = (restrict K hr).comp (observed ψ hu) ∧
      τ (AdjoinRoot.root P) = emit K (fun n => σ (y (r n))) := by
  have he : (point σ).comp (IsLocalization.lift hz : Functions k E →+* Sequences L) =
      (observed ψ hu).comp (baseMap χ hi) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Params k E))
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply,baseMap,observed,IsFractionRing.lift_algebraMap,
      IsLocalization.lift_eq]
    exact hc p
  have ht := congrArg (point σ) (specialized φ hQ hz y hy)
  rw [hom_eval₂,he,map_zero] at ht
  have hl := (Polynomial.map_ne_zero_iff (baseMap χ hi).injective).mpr hF
  exact lifted_factor (observed ψ hu) hl (y := point σ (↑y)) (by rw [eval₂_map];exact ht)

end RPH.Series
