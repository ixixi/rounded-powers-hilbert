module

public import RPH.BaseJacobianPole

@[expose] public section


/-! Simultaneous polar equations on the affine cover. The horizontal
case uses the ordinary Jacobian of the given untranslated morphism. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.LogForm RPH.Projection RPH.Laurent RPH.Series RPH.DivisorOrder
open scoped Classical
namespace RPH.ModelHeight.OverBase
open Cover
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Base.ring Base.alg Base.ft Base.dom Base.integral Base.op Base.proper Base.sm
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral Cover.op Cover.proper Cover.sm
attribute [local instance] Family.ft PoleChart.inhabited
variable {K E Ω I : Type} [Field K] [Field E] [Field Ω] {ρ : K →+* E} {x : I → E}
    {B : Base ρ x} [NumberField K] {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K}
    {P : Split (f.W c) p l} [Algebra (RingOf E f.s l) Ω] {η : Ω} {V : Cover f P ρ η}
    {σ : V.X.functionField ≃+* Ω} {β : B.X.functionField ≃+* E} {τ : OverBase V B}
    [Algebra K E] [Algebra K Ω] [Algebra E Ω] {n : ℕ}
    {g : V.X ⟶ ChartTarget.space B.X f.s l} {u : Fin n → E} {v : B.X → Fin n → E}
    {L : ∀ y, LocalData V y} [Fintype I]
    [IsScalarTower K E Ω] [IsScalarTower E (RingOf E f.s l) Ω]
    [Algebra (TorusField E f.s l) Ω] [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω]

set_option maxHeartbeats 1400000 in
theorem JacobianDecomposition.pole_equations (H : τ.JacobianDecomposition σ β g u v L)
    (M : Arithmetic V.π) (F : Family (V.i ≫ M.j) V.ι) (j : I → F.I)
    (hj : ∀ i, F.w (j i) = algebraMap E Ω (x i))
    (hσ : Compatible V σ) (hc : ∀ y, (L y).embed = fromStalk σ y) (hcoh : Coherent L)
    (hreg : RegularFactorial) (hx : IntermediateField.adjoin K (Set.range x) = ⊤)
    (hρ : ρ = algebraMap K E)
    (setup : Setup) (h : BranchPurity) (p : Ideal (integralClosure (RingOf E f.s l) Ω)) [p.IsPrime]
    (hp : p.height = 1) (hn : ¬ Algebra.IsEtaleAt (RingOf E f.s l) p)
    (hr : ∀ r : Ideal (integralClosure (RingOf E f.s l) Ω), r.IsPrime →
      r.height = 1 → r ≠ p → LocalFraction r η) : Nonempty (PoleEq M F L σ j x) := by
  obtain ⟨T,hT⟩ := pole_charts M F L σ setup hσ hcoh
  let C : T → Type := fun i : T => Γ(V.X,i.val.U)
  let _ : ∀ i, Algebra (C i) Ω := fun i : T => (inField σ i.val.U).toAlgebra
  have : ∀ i, IsDomain (C i) := fun i : T => inferInstanceAs (IsDomain Γ(V.X,i.val.U))
  have : ∀ i, IsFractionRing (C i) Ω := fun i : T => fraction_affine σ i.val.affine
  have : ∀ i, IsNoetherianRing (C i) := fun i : T => i.val.noetherian
  have : ∀ i, IsIntegrallyClosed (C i) := fun i : T =>
    normal_open V hreg _ i.val.affine i.val.inhabited
  have hf := fun i : T => open_equations σ _ L hc i.val.affine _ _ i.val.he i.val.hd
  have ha := fun i : T => i.val.denoms j hj hσ hρ hx
  have hm (i : T) (r : Ideal (C i)) (hr : r.IsMaximal) : ∃ y, SameEquation L i.val.e r y := by
    obtain ⟨y,he,_⟩ := hf i r hr.isPrime
    exact ⟨y,he⟩
  choose w hw using fun i => (show ∃ w : C i, algebraMap (C i) Ω w = i.val.e from
    regular_on_open L (hm i))
  let A := fun i : T => i.val.base (x := x) j
  let D := fun i : T => i.val.δ
  have hor (i : T) (r : Ideal (C i)) (h' : r.IsPrime) (h1 : r.height = 1)
      (hu : ¬LocalFraction r η) (he : w i ∉ r) (hd : D i ∉ r) : ∃ b, A i b ∈ r := by
    by_contra! hb
    obtain ⟨y,hf',hD⟩ := hf i r h'
    rw [← hw i] at hf'
    exact he (H.horizontal_mem (hc y) setup h p hp hn hr h1 hu hf' hD hd (ha i) hb)
  obtain ⟨s,m,hq⟩ := global_pole_bound C η w D A hor
  choose q hq' using fun i => (show ∃ q : C i, algebraMap (C i) Ω q =
    η * algebraMap (C i) Ω (w i) ^ m * algebraMap (C i) Ω ((∏ b ∈ s, A i b) ^ m) *
      algebraMap (C i) Ω (D i) ^ m from hq i)
  refine ⟨⟨T,hT,s,m,w,q,fun i => ⟨hw i,?_⟩⟩⟩
  change algebraMap (C i) Ω (q i) = η *
    algebraMap (C i) Ω (w i ^ m * (∏ b ∈ s, A i b) ^ m * D i ^ m)
  simp only [hq' i,map_mul,map_pow,mul_assoc]

end RPH.ModelHeight.OverBase
