module

public import RPH.BaseJacobianFactor
public import RPH.LogFrames

@[expose] public section


/-! Transfer the vanishing order in adapted parameters to the
ordinary Jacobian when the pulled back base coefficient is a unit. -/
noncomputable section
open Module CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta IsLocalRing
open RPH.Projection RPH.Laurent RPH.Series RPH.ModelHeight
namespace RPH.LogForm.LocalData
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral Cover.op Cover.proper Cover.sm
variable {K E Ω : Type} [Field K] [Field E] [Field Ω] {ρ : K →+* E}
    [NumberField K] {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K}
    {P : Split (f.W c) p l} [Algebra (RingOf E f.s l) Ω] {η : Ω} {V : Cover f P ρ η}
    [Algebra K E] [Algebra K Ω] [Algebra E Ω] {y : V.X} (L : LocalData V y)

/-- In the ramified case retain the same exponent as in the parameter
equation. In the contracted case two coordinates have a common factor. -/
def JacobianOrder (j : O y) : Prop :=
  let _ := L.ka
  let ι := Slots (Fin L.n) f.s l
  ∃ (t : Fin f.s → (O y)ˣ) (z : Fin l → O y),
    torusIn E Ω l = (fun i => L.embed (t i)) ∧ affineIn E Ω f.s = L.embed ∘ z ∧
    ∃ (x : ι → O y) (M : Matrix ι ι (O y)), IsUnit M.det ∧
      jacobian L.b x = M * jacobian L.b (coordinates L.x t z) ∧
      ∃ π ∈ maximalIdeal (O y),
        (∃ (i : ι) (u : O y) (e : ℕ), 1 < e ∧ x i = u * π ^ e ∧ π ^ (e - 1) ∣ j) ∨
        (∃ i k, i ≠ k ∧ π ∣ x i ∧ π ∣ x k ∧ π ∣ j)

theorem jacobian_order {j : O y} (h : L.Adapted)
    (hj : Related L.embed L.j (L.embed j)) : L.JacobianOrder j := by
  let _ := L.ka
  let _ := L.oa
  have := L.tower
  have := L.frac
  obtain ⟨t,z,ht,hz,x,M,hM,hx,π,hπ,h⟩ := h
  obtain ⟨r,hr⟩ := hj
  have he : L.j = interior L.d L.b L.x t z L.r L.a₀ := by
    unfold LocalData.j
    rw [ht,hz]
    rfl
  have hd (q w : O y) (hw : interior L.d L.b L.x t z L.r L.a₀ = L.embed (q*w)) :
      q ∣ j := by
    have hi : Function.Injective L.embed := IsFractionRing.injective _ _
    have eq : j * ↑r = q*w := hi ((map_mul _ _ _).trans (hr.symm.trans (he.trans hw)))
    exact r.isUnit.dvd_mul_right.mp ⟨_,eq⟩
  refine ⟨t,z,ht,hz,x,M,hM,hx,π,hπ,?_⟩
  rcases h with ⟨i,u,e,he',hi⟩|⟨i,k,hik,hi,hk⟩
  · obtain ⟨w,hw⟩ := ramified_zero L.d L.b L.x t z x M hM hx L.cleared i u π he' hi
    exact Or.inl ⟨i,u,e,he',hi,hd _ w hw⟩
  obtain ⟨w,hw⟩ := contracted_zero L.d L.b L.x t z x M hM hx L.cleared hik π hi hk
  exact Or.inr ⟨i,k,hik,hi,hk,hd _ w hw⟩

theorem JacobianOrder.vanishes {L : LocalData V y} {j : O y} (h : L.JacobianOrder j) :
    j ∈ maximalIdeal (O y) := by
  obtain ⟨_,_,_,_,_,_,_,_,π,hπ,h⟩ := h
  apply Ideal.mem_of_dvd _ _ hπ
  rcases h with ⟨_,_,e,he,_,hd⟩|⟨_,_,_,_,_,hd⟩
  · exact (dvd_pow_self π (show e - 1 ≠ 0 by omega)).trans hd
  exact hd

end RPH.LogForm.LocalData
