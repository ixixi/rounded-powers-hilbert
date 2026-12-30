module

public import RPH.ModelHeightPoleChart

@[expose] public section


/-! Uniform pole equations expressed in the arithmetic frames. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.ModelHeight.Fibre RPH.Projection RPH.Laurent RPH.LogForm
open RPH.DivisorOrder RPH.Series
open scoped Classical
namespace RPH.ModelHeight.Cover
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper Family.ft
variable {K E Ω α : Type} [Field K] [NumberField K] [Field E] [Field Ω] [Fintype α]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    [Algebra K E] [Algebra E Ω] [Algebra K Ω]
    (M : Arithmetic V.π) (F : Family (V.i ≫ M.j) V.ι)
    (L : ∀ y, LocalData V y) (σ : V.X.functionField ≃+* Ω)

attribute [local instance] PoleChart.inhabited
variable {x : α → E} (u : α → F.I)

structure PoleEq (x : α → E) where
  T : Finset (PoleChart M F L σ)
  cover : ∀ y : V.X, ∃ W ∈ T, y ∈ W.U
  s : Finset (BaseForm K x)
  m : ℕ
  w : ∀ i : T, Γ(V.X,i.val.U)
  q : ∀ i : T, Γ(V.X,i.val.U)
  eq : ∀ i : T, let g := inField σ i.val.U
                g (w i) = i.val.e ∧ g (q i) = η *
                  g (w i ^ m * (∏ b ∈ s, i.val.base u b) ^ m * i.val.δ ^ m)

variable [IsScalarTower K E Ω] [IsScalarTower E (RingOf E f.s l) Ω]
    [Algebra (TorusField E f.s l) Ω] [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω]

set_option maxHeartbeats 900000 in
theorem pole_equations (hu : ∀ j : α, F.w (u j) = algebraMap E Ω (x j))
    (hσ : Compatible V σ) (hc : ∀ y, (L y).embed = fromStalk σ y) (hcoh : Coherent L)
    (hnorm : ∀ U : V.X.Opens, IsAffineOpen U → Nonempty U → IsIntegrallyClosed Γ(V.X,U))
    (hx : IntermediateField.adjoin K (Set.range x) = ⊤) (hρ : ρ = algebraMap K E)
    (setup : Setup) (h : BranchPurity) (p : Ideal (integralClosure (RingOf E f.s l) Ω)) [p.IsPrime]
    (hp : p.height = 1) (hn : ¬ Algebra.IsEtaleAt (RingOf E f.s l) p)
    (hr : ∀ r : Ideal (integralClosure (RingOf E f.s l) Ω), r.IsPrime →
      r.height = 1 → r ≠ p → LocalFraction r η) : Nonempty (PoleEq M F L σ u x) := by
  obtain ⟨T,hT⟩ := pole_charts M F L σ setup hσ hcoh
  let C : T → Type := fun i : T => Γ(V.X,i.val.U)
  let _ : ∀ i, Algebra (C i) Ω := fun i : T => (inField σ i.val.U).toAlgebra
  have : ∀ i, IsDomain (C i) := fun i : T => inferInstanceAs (IsDomain Γ(V.X,i.val.U))
  have : ∀ i, IsFractionRing (C i) Ω := fun i : T => fraction_affine σ i.val.affine
  have : ∀ i, IsNoetherianRing (C i) := fun i : T => i.val.noetherian
  have : ∀ i, IsIntegrallyClosed (C i) := fun i : T => hnorm _ i.val.affine i.val.inhabited
  have hf := fun i : T => open_equations σ _ L hc i.val.affine _ _ i.val.he i.val.hd
  have ha := fun i : T => i.val.denoms u hu hσ hρ hx
  have hm (i : T) (r : Ideal (C i)) (hr : r.IsMaximal) :
      ∃ y, SameEquation L i.val.e r y := by
    obtain ⟨y,he,_⟩ := hf i r hr.isPrime
    exact ⟨y,he⟩
  obtain ⟨s,m,w,q,he⟩ := cover_equations (I := ↥T) L C (fun i : T => i.val.e)
    (fun i : T => i.val.δ) (fun i : T => i.val.base (x := x) u) hm (by
      intro i r h' h1 hv hd hb
      obtain ⟨y,he,hD⟩ := hf i r h'
      exact ⟨y,he,horizontal_adapted L h p hp hn hr h1 hv he hD hd (ha i) hb⟩)
  refine ⟨⟨T,hT,s,m,w,q,fun i => ?_⟩⟩
  exact ⟨(he i).1,(he i).2.trans (congrArg (· * _) V.pole)⟩

end RPH.ModelHeight.Cover
