module

public import RPH.LogReduction

@[expose] public section


/-! A rational function regular off D has its denominator supported on
D at every point where its reciprocal is a regular function. -/
noncomputable section
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta RPH.DivisorOrder
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] {Ω : Type} [Field Ω]
    (σ : X.functionField ≃+* Ω) (D : X.IdealSheafData)
    {u : Ω} (hu : ∀ y : X, y ∉ D.support → u ∈ (fromStalk σ y).range)

include hu

theorem polar_on_open (U : X.affineOpens) [Nonempty U.1] :
    let _ := (inField σ U.1).toAlgebra
    D.ideal U ≤ (polarIdeal (D := Γ(X,U.1)) u).radical := by
  intro _
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun p hp => ?_
  obtain ⟨hp,hprime⟩ := hp
  let z : Spec Γ(X,U.1) := ⟨p,hprime⟩
  let y := U.2.isoSpec.inv z
  have hy : U.2.primeIdealOf y = z := by
    change U.2.isoSpec.hom (U.2.isoSpec.inv z) = _
    rw [← Scheme.Hom.comp_apply,Iso.inv_hom_id]
    rfl
  have hD : y.val ∈ D.support := by
    by_contra h
    obtain ⟨a,ha⟩ := hu _ h
    have h' := stalk_fraction σ U.2 y a
    rw [ha,hy] at h'
    obtain ⟨b,hb,h'b⟩ := h'
    exact hb (hp h'b)
  intro a ha
  have h : y.val ∉ X.basicOpen a :=
    (X.mem_zeroLocus_iff _ _).mp ((Scheme.IdealSheafData.mem_support_iff_of_mem
      (U := U) y.property).mp hD) a ha
  have hm := stalk_prime U.2 y a (mem_nonunits_iff.mpr
    (mt (X.mem_basicOpen a _ y.property).mpr h))
  rw [hy] at hm
  exact hm

theorem inverse_support {y : X} {a : O y} (he : fromStalk σ y a * u = 1) :
    idealAt D y ≤ (Ideal.span {a}).radical := by
  obtain ⟨U,ha,hy,_⟩ := exists_isAffineOpen_mem_and_subset (X := X)
    (x := y) (U := ⊤) trivial
  have : Nonempty U := ⟨⟨y,hy⟩⟩
  let _ := (inField σ U).toAlgebra
  let _ := (fromStalk σ y).toAlgebra
  have := fraction_stalk σ y
  rw [ideal_on_affine D ⟨U,ha⟩ hy,Ideal.map_le_iff_le_comap]
  intro b hb
  obtain ⟨m,c,hc⟩ := polar_on_open σ D hu ⟨U,ha⟩ hb
  change inField σ U (b^m) * u = inField σ U c at hc
  change X.presheaf.germ U y hy b ∈ (Ideal.span {a}).radical
  refine ⟨m,Ideal.mem_span_singleton.mpr ⟨X.presheaf.germ U y hy c,?_⟩⟩
  apply IsFractionRing.injective (O y) Ω
  change fromStalk σ y _ = fromStalk σ y _
  rw [← map_pow,map_mul,fromStalk_germ σ hy,fromStalk_germ σ hy,← hc,mul_left_comm,he,mul_one]

theorem supported_reciprocal {y : X} {a : O y} (he : fromStalk σ y a * u = 1)
    {n : ℕ} {d : Fin n → O y} (hd : idealAt D y = Ideal.span {∏ i, d i}) :
    Supported d a := by
  intro p hp hx
  have h := inverse_support σ D hu he
  rw [hd,Ideal.span_singleton_le_iff_mem] at h
  obtain ⟨m,hm⟩ := h
  exact hp.mem_of_pow_mem _ ((Ideal.span_singleton_le_iff_mem p).mpr hx hm)

end RPH.LogForm
