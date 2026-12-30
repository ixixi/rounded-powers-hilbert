module

public import RPH.LogUnits
public import RPH.LogExtend

@[expose] public section


/-! A local equation of the divisor at infinity in either projective
chart, up to multiplication by a unit. -/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
namespace RPH.LogForm
variable {C L : Type} [CommRing C] [Field L]

def Infinity (O : Subring L) (t h : L) : Prop :=
  (h = 1 ∧ t ∈ O) ∨ (h*t = 1 ∧ h ∈ O)

theorem infinity_related {g : C →+* L} (hi : Function.Injective g)
    {x y t : L} (h : Infinity g.range t x) (k : Infinity g.range t y) : Related g x y := by
  rcases h with ⟨rfl,h⟩|⟨e,h⟩ <;> rcases k with ⟨rfl,k⟩|⟨d,k⟩
  · exact same _ _
  · exact related_symm (related_unit hi k h d)
  · exact related_unit hi h k e
  · have he := mul_right_cancel₀ (right_ne_zero_of_mul_eq_one d) (e.trans d.symm)
    rw [he]
    exact same _ _

theorem infinity_chart [Algebra C L] {n : ℕ} {d : Fin n → C} (hd : ∀ i, Prime (d i))
    {u : L} {h : C} (hu : AffineChart d u h) [IsDomain C] [IsFractionRing C L] :
    Infinity (algebraMap C L).range u (algebraMap C L h) := by
  rcases hu with ⟨rfl,hu⟩|⟨rfl,hu⟩
  · exact Or.inl ⟨map_one _,hu⟩
  have hn : h ≠ 0 := by
    intro hh
    have he := hu ⊥ inferInstance (by simp [hh])
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => (hd i).ne_zero) (Ideal.mem_bot.mp he)
  exact Or.inr ⟨mul_inv_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective C L)).mpr hn),⟨_,rfl⟩⟩

variable {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (σ : X.functionField ≃+* L)
theorem infinity_near {y : X} {t h : L} (he : Infinity (fromStalk σ y).range t h) :
    ∀ᶠ z in 𝓝 y, Infinity (fromStalk σ z).range t h := by
  rcases he with ⟨he,h⟩|⟨he,h⟩
  · filter_upwards [nearby σ h] with z hz
    exact Or.inl ⟨he,hz⟩
  · filter_upwards [nearby σ h] with z hz
    exact Or.inr ⟨he,hz⟩

end RPH.LogForm
