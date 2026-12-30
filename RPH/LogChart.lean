module

public import RPH.LogEffective
public import RPH.LogLaurent
public import RPH.ModelHeightApply

@[expose] public section


/-! The chart functions used in the height argument, viewed in the function
field. The same equation for J works at every place and in the zero chart. -/
noncomputable section
open Module RPH.Box RPH.Moving RPH.Projection RPH.ModelHeight
open RPH.Laurent RPH.GenericLaurent
namespace RPH.LogForm
variable {K E L R C α β : Type} [Field K] [NumberField K] [Field E] [Field L]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} (f : LocalFrame a K) (P : Split (f.W c) p l)
    [Algebra K L] [Algebra (RingOf E f.s l) L]
    [CommRing R] [Algebra K R] (ι : R →+* L) (u : ModelHeight.Index f.s l → R)
    (tor : (Fin f.s → ℤ) → R) (hc : ∀ r, ι (algebraMap K R r) = algebraMap K L r)
    (hu : ∀ j, ι (u j) = algebraMap (RingOf E f.s l) L (monomial E f.s l j))
    (ht : ∀ b ∈ f.support, ι (tor b) = algebraMap (RingOf E f.s l) L (torusMon E l b))

def chartCoefficients (v : RPH.Place K) (b : Fin f.s → ℤ) (j : Fin l) : K :=
  f.coeff c v (f.value b) (P.pick j)

include hc hu ht in
theorem chart_translation (v : RPH.Place K) (j : Fin l) :
    ι (translated f P u tor v j) =
      shifted (affineIn E L f.s) (characterIn E L l) f.support (chartCoefficients f P v) j := by
  rw [translated,map_sub,hu,map_sum,shifted]
  refine congrArg (_ - ·) (Finset.sum_congr rfl ?_)
  intro b hb
  rw [map_mul,ht b hb,hc]
  rfl

variable [CommRing C] [IsDomain C] [Algebra K C] [Algebra C L] [IsScalarTower K C L]
    [IsFractionRing C L] [Fintype β] [Fintype α] [DecidableEq α]
    (d : β → C) (hd : ∀ b, Prime (d b))
    (b : Basis (Slots α f.s l) C (KaehlerDifferential K C)) (x : α → C)
    (hT : ∀ i, TorusChart d (torusIn E L (s := f.s) l i))
    {r : L} {s : C} (hr : r * algebraMap C L s ∈ (algebraMap C L).range)

include hc hu ht hd hT hr in
theorem chart_effective (v : RPH.Place K) (h : Fin l → C)
    (hU : ∀ i, AffineChart d (ι (translated f P u tor v i)) (h i)) :
    J d b x (torusIn E L l) (affineIn E L f.s) r s *
      algebraMap C L (∏ i, h i) ∈ (algebraMap C L).range := by
  refine effective_at d hd b x _ _ hT (characterIn E L l) character_zero character_mul
    (fun _ => rfl) f.support (chartCoefficients f P v) h ?_ hr
  intro i
  rw [← chart_translation f P ι u tor hc hu ht]
  exact hU i

include hd hT hr in
theorem zero_effective (h : Fin l → C)
    (hU : ∀ i, AffineChart d (affineIn E L f.s i) (h i)) :
    J d b x (torusIn E L l) (affineIn E L f.s) r s *
      algebraMap C L (∏ i, h i) ∈ (algebraMap C L).range := by
  refine effective_at d hd b x _ _ hT (characterIn E L l) character_zero character_mul
    (fun _ => rfl) ∅ (fun _ _ => 0) h ?_ hr
  simpa [shifted] using hU

end RPH.LogForm
