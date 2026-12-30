module

public import RPH.LogFinite
public import RPH.LogVanishing
public import RPH.LogSelection

@[expose] public section


/-! The rational coordinates of the local logarithmic calculation are
provided by the given projective maps. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.Projection RPH.ModelHeight RPH.Laurent RPH.Series
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {K E Ω α : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    (σ : V.X.functionField ≃+* Ω) (hσ : Compatible V σ)
    {y : V.X} {m : ℕ} {d : Fin m → O y} (hd : idealAt V.D y = Ideal.span {∏ j, d j})
include hσ hd

theorem projective_affine (q : V.X ⟶ RPH.ProjectiveLine.line) (r : V.R)
    (hq : V.i ≫ q = atValue r ≫ RPH.ProjectiveLine.chart)
    (hr : ∀ y : V.X, y ∉ V.D.support → V.ι r ∈ (fromStalk σ y).range) :
    let _ := (fromStalk σ y).toAlgebra
    ∃ z, AffineChart d (V.ι r) z := by
  let _ := (fromStalk σ y).toAlgebra
  rcases two_coordinates σ hσ q r hq y with hr'|⟨b,hb⟩
  · exact ⟨1,Or.inl ⟨rfl,hr'⟩⟩
  exact ⟨b,Or.inr ⟨(inv_eq_of_mul_eq_one_right hb).symm,
    supported_reciprocal σ V.D hr hb hd⟩⟩

theorem projective_zero (i : Fin l) :
    let _ := (fromStalk σ y).toAlgebra
    ∃ z, AffineChart d (affineIn E Ω f.s i) z := by
  have h := projective_affine σ hσ hd _ _ (V.hq (.inr i)) (original_regular σ hσ _)
  rw [V.hu] at h
  exact h

theorem projective_torus (i : Fin f.s) :
    let _ := (fromStalk σ y).toAlgebra
    TorusChart d (torusIn E Ω l i) := by
  let _ := (fromStalk σ y).toAlgebra
  have ht : V.ι (V.u (.inl (i,true))) = torusIn E Ω l i := V.hu _
  rcases two_coordinates σ hσ _ _ (V.hq (.inl (i,true))) y with ⟨z,hz⟩|⟨z,hz⟩
  · have he : fromStalk σ y z * V.ι (V.u (.inl (i,false))) = 1 := by
      rw [hz,ht,mul_comm,torus_reciprocal]
    exact ⟨z,supported_reciprocal σ V.D (original_regular σ hσ _) he hd,
      Or.inl (hz.trans ht).symm⟩
  exact ⟨z,supported_reciprocal σ V.D (original_regular σ hσ _) hz hd,
    Or.inr (ht.symm.trans (inv_eq_of_mul_eq_one_right hz).symm)⟩

variable [Algebra K E] [Algebra E Ω] [Algebra K Ω]
    [IsScalarTower E (RingOf E f.s l) Ω] [IsScalarTower K E Ω] (hρ : ρ = algebraMap K E)
include hρ in
theorem projective_translate (v : RPH.Place K) (j : Fin l) :
    let _ := (fromStalk σ y).toAlgebra
    ∃ z, AffineChart d (V.ι (translated f P V.u V.tor v j)) z := by
  obtain ⟨q,hq⟩ := V.extra v j
  exact projective_affine σ hσ hd q _ hq (translated_regular σ hσ hρ v j)

omit hd [Algebra K Ω] [IsScalarTower E (RingOf E f.s l) Ω] [IsScalarTower K E Ω] in
theorem projective_parameters [Fintype α] (x : α → E)
    (hx : IntermediateField.adjoin K (Set.range x) = ⊤) (hV : V.extendsOn (baseValues x Ω))
    (y : V.X) :
    ∃ (n : ℕ) (b : Fin n → E) (c : Fin n → O y),
      IsTranscendenceBasis K b ∧ fromStalk σ y ∘ c = algebraMap E Ω ∘ b := by
  classical
  apply regular_lifts x hx _
  intro i
  obtain ⟨r,q,hr,hq⟩ := hV _ (Finset.mem_image_of_mem (algebraMap E Ω ∘ x) (Finset.mem_univ i))
  have h := two_coordinates σ hσ q r hq y
  rw [hr] at h
  exact h

end RPH.LogForm
