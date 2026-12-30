module

public import RPH.BaseJacobianForm

@[expose] public section


/-! Removing the torus denominators and changing the frames of the
squared pole divisor only introduces units on the interior. -/
noncomputable section
open Module KaehlerDifferential
namespace RPH.LogForm
variable {K E L C ι : Type} [Field K] [Field E] [Field L] [CommRing C]
    [Algebra K E] [Fintype ι] [DecidableEq ι]
    [Algebra K L] [Algebra E L] [IsScalarTower K E L] {s l : ℕ}

theorem volume_factored {g : C →+* L} (hi : Function.Injective g)
    (b : Basis ι E (KaehlerDifferential K E)) {w : ι → E}
    (hw : ∀ i, b i = D K E (w i))
    (d : Basis (Slots ι s l) L (KaehlerDifferential K L))
    (u v : ι → E) (p : ι → L) (t : Fin s → L) (Z : Fin l → L)
    (ht : ∀ i, ∃ r : Cˣ, t i = g r) {a : C} (ha : IsUnit a)
    (hp : ∀ i, Infinity g.range (algebraMap E L (u i)) (p i))
    (hv : ∀ i, Infinity g.range (algebraMap E L (u i)) (algebraMap E L (v i))) :
    Related g (volume d (algebraMap E L ∘ u) t Z * g a * ∏ i, p i ^ 2)
      (productJacobian d (algebraMap E L ∘ w) t Z * algebraMap E L (correctedBase b u v)) := by
  obtain ⟨r,rfl⟩ := ha
  have h : Related g (∏ i, p i ^ 2) (∏ i, (algebraMap E L (v i)) ^ 2) := by
    apply related_prod
    intro i
    have H := infinity_related hi (hp i) (hv i)
    rw [pow_two,pow_two]
    exact related_mul H H
  rw [volume_base_change b hw,correctedBase,map_mul,map_prod]
  simp only [map_pow]
  rw [mul_left_comm (productJacobian _ _ _ _),← mul_assoc (algebraMap E L _)
    (productJacobian _ _ _ _)]
  refine related_mul (related_trans ⟨r,rfl⟩ ?_) h
  exact related_mul (same _ _) (productJacobian_volume d _ Z ht)

theorem related_ideal [IsDomain C] {g : C →+* L} (hi : Function.Injective g)
    {a b : C} (h : Related g (g a) (g b)) : Ideal.span {a} = Ideal.span {b} := by
  obtain ⟨w,hw⟩ := h
  rw [← map_mul] at hw
  exact (Ideal.span_singleton_eq_span_singleton.mpr ⟨w,(hi hw).symm⟩).symm

end RPH.LogForm
