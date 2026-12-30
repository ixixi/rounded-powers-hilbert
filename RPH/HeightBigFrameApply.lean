module

public import RPH.HeightBigFrame
public import RPH.HeightBigCoordinates

@[expose] public section


/-! Recover all coordinates from a nonvanishing section on the affine
chart. This applies to the same sections used in the height estimate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Projection RPH.Laurent RPH.Series
open scoped Classical
namespace RPH.ModelHeight.Cover
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper

variable {K E Ω I : Type} [Field K] [NumberField K] [Field E] [Field Ω] [Fintype I]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω}
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))
local notation "valOf" => OAI.NumberTheory.Vojta.value
variable (V : Cover f P ρ η) {H : V.X.Modules}

omit [Fintype I] in
theorem integral_of_frame (setup : Setup) (d : Metric V.π H) (s : I → Γ(d.m.ext,⊤))
    (j : I) (ht : ∀ x, Generates H (restrictSection d.m (s j)) (V.i x) (by simp)) :
    ∃ g : I → V.R, g j = 1 ∧
      (∀ i, valOf d.b (restrictSection d.m (s i)) V.fieldPoint (by simp) /
        valOf d.b (restrictSection d.m (s j)) V.fieldPoint (by simp) = V.ι (g i)) ∧
      ∀ (F : Type) [Field F] [Algebra K F] (y : V.R →ₐ[K] F),
        ∃ z : F, z ≠ 0 ∧ ∀ i, valOf d.b (restrictSection d.m (s i))
          (spMap y.toRingHom ≫ V.i) (by simp) = z * y (g i) := by
  let t (i) : Γ(H,⊤) := restrictSection d.m (s i)
  choose g hg using fun i => Fibre.affine_frame V.i setup d.b (t j) ht (t i)
  have hu (F : Type) [Field F] (p : V.R →+* F) :
      valOf d.b (t j) (spMap p ≫ V.i) trivial ≠ 0 :=
    ((setup.fibre d.b (spMap p ≫ V.i)).unit (t j) trivial (ht (supp (spMap p)))).ne_zero
  refine ⟨g,V.inj ?_,fun i => hg i Ω V.ι,?_⟩
  · rw [← hg j Ω V.ι,map_one,div_self (hu Ω V.ι)]
  intro F _ _ y
  refine ⟨_,hu F y.toRingHom,fun i => ?_⟩
  exact ((div_eq_iff (hu F y.toRingHom)).mp (hg i F y.toRingHom)).trans (mul_comm _ _)

theorem big_and_integral_of_frame (setup : Setup) (hh : IsLine H)
    (W : Finset Ω)
    (hw : let _ := (RingHom.comp κ₀ ρ).toAlgebra
          Algebra.IsAlgebraic (IntermediateField.adjoin K (↑W : Set Ω)) Ω)
    (d : Metric V.π H) (s : I → Γ(d.m.ext,⊤)) (c₀ : ℝ)
    (hc : 0 < c₀) (hgen : ∀ y : d.m.Y, ∃ k, Generates d.m.ext (s k) y trivial)
    (hlow : d.lower s c₀)
    (j : I) (ht : ∀ x, Generates H (restrictSection d.m (s j)) (V.i x) (by simp))
    (hg : ∀ w ∈ W, ∃ i, valOf d.b (restrictSection d.m (s i)) V.fieldPoint (by simp) /
        valOf d.b (restrictSection d.m (s j)) V.fieldPoint (by simp) = w) :
    Big V.π H ∧ IntegralGenerators V.i V.hi V.ι d (RingHom.id Ω) := by
  obtain ⟨g,hj,he,hval⟩ := V.integral_of_frame setup d s j ht
  refine V.big_and_integral_generators setup hh W hw d s g c₀ hc hgen hlow ⟨j,hj⟩ ?_ hval
  intro w hW
  obtain ⟨i,hi⟩ := hg w hW
  exact ⟨i,(he i).symm.trans hi⟩

end RPH.ModelHeight.Cover
