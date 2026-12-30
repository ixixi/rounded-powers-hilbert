module

public import RPH.SimplePrimeTwin

@[expose] public section

noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.ModelHeight.Fibre RPH.Projection RPH.Laurent RPH.LogForm
open RPH.DivisorOrder RPH.Series
open scoped Classical
open RPH.ModelHeight.Cover
namespace RPH.SimplePrime
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper Family.ft
variable {K E Ω α : Type} [Field K] [NumberField K] [Field E] [Field Ω] [Fintype α]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    [Algebra K E] [Algebra E Ω] [Algebra K Ω]
    (M : Arithmetic V.π) (F : ModelHeight.Family (V.i ≫ M.j) V.ι)
    (L : ∀ y, LocalData V y) (σ : V.X.functionField ≃+* Ω)

    (Y : Extra V)

attribute [local instance] PoleChart.inhabited
variable {x : α → E} (u : α → F.I)

/-- A power of the old effective divisor and a vertical correction absorb
all excess poles. The enlarged boundary enters with multiplicity one. -/
structure TwinEq (x : α → E) where
  T : Finset (Twin M F L σ Y)
  cover : ∀ y : V.X, ∃ W ∈ T, y ∈ W.W.U
  s : Finset (BaseForm K x)
  m : ℕ
  w : ∀ i : T, Γ(V.X,i.val.W.U)
  q : ∀ i : T, Γ(V.X,i.val.W.U)
  eq : ∀ i : T, let g := inField σ i.val.W.U
                g (w i) = i.val.W.e ∧ g (q i) = (η * g i.val.δ) *
                  g (w i ^ m * (∏ b ∈ s, i.val.W.base u b) ^ m * i.val.W.δ ^ m)

variable [IsScalarTower K E Ω] [IsScalarTower E (RingOf E f.s l) Ω]
set_option maxHeartbeats 1550000 in
theorem twin_equations (hj : ∀ i, F.w (u i) = algebraMap E Ω (x i))
    (hσ : Compatible V σ) (hc : ∀ y, (L y).embed = fromStalk σ y) (hcoh : Coherent L)
    (hreg : RegularFactorial) (hx : IntermediateField.adjoin K (Set.range x) = ⊤)
    (hρ : ρ = algebraMap K E) (setup : Setup)
    (hsimp : ∀ {C : Type} [CommRing C] [Algebra C Ω] [IsDomain C]
      [IsNoetherianRing C] [IsIntegrallyClosed C] [IsFractionRing C Ω]
      {r : Ideal C} [r.IsPrime], r.height = 1 → ¬LocalFraction r η →
      ∀ {y : V.X} {e : C}, SameEquation L (algebraMap C Ω e) r y →
      ∀ {D : C}, BoundaryEquation L D y → D ∉ r →
      ∀ {A : BaseForm K x → C}, Denominators Ω E A → (∀ b, A b ∉ r) →
      ∀ δ : C, δ ∈ r → LocalFraction r (η * algebraMap C Ω δ) ∨ e ∈ r) :
    Nonempty (TwinEq M F L σ Y u x) := by
  obtain ⟨T,hT⟩ := twin_charts M F L σ Y setup hσ hcoh
  let C : T → Type := fun i : T => Γ(V.X,i.val.W.U)
  let _ : ∀ i, Algebra (C i) Ω := fun i : T => (inField σ i.val.W.U).toAlgebra
  have : ∀ i, IsDomain (C i) := fun i : T => inferInstanceAs (IsDomain Γ(V.X,i.val.W.U))
  have : ∀ i, IsFractionRing (C i) Ω := fun i : T => fraction_affine σ i.val.W.affine
  have : ∀ i, IsNoetherianRing (C i) := fun i : T => i.val.W.noetherian
  have : ∀ i, IsIntegrallyClosed (C i) := fun i : T =>
    normal_open V hreg _ i.val.W.affine i.val.W.inhabited
  have hf := fun i : T => open_equations σ _ L hc i.val.W.affine _ _ i.val.W.he i.val.W.hd
  have ha := fun i : T => i.val.W.denoms u hj hσ hρ hx
  have hm (i : T) (r : Ideal (C i)) (hr : r.IsMaximal) : ∃ y, SameEquation L i.val.W.e r y := by
    obtain ⟨y,he,_⟩ := hf i r hr.isPrime
    exact ⟨y,he⟩
  choose w hw using fun i => (show ∃ w : C i, algebraMap (C i) Ω w = i.val.W.e from
    regular_on_open L (hm i))
  let A := fun i : T => i.val.W.base (x := x) u
  let D := fun i : T => i.val.W.δ
  let a (i : T) := η * algebraMap (C i) Ω i.val.δ
  have hor (i : T) (r : Ideal (C i)) (h' : r.IsPrime) (h1 : r.height = 1)
      (hu : ¬LocalFraction r (a i)) (he : w i ∉ r) (hd : D i ∉ r) : ∃ b, A i b ∈ r := by
    by_contra! hb
    obtain ⟨y,hf',hD⟩ := hf i r h'
    rw [← hw i] at hf'

    have hu' : ¬LocalFraction r η := fun h => hu (local_mul h i.val.δ)
    have hδ := pole_in_boundary i.val setup hσ r h' hu'
    exact (hsimp h1 hu' hf' hD hd (ha i) hb i.val.δ hδ).elim hu he
  obtain ⟨s,m,hq⟩ := varying_pole_bound C a w D A hor
  choose q hq' using fun i => (show ∃ q : C i, algebraMap (C i) Ω q =
    a i * algebraMap (C i) Ω (w i) ^ m * algebraMap (C i) Ω ((∏ b ∈ s, A i b) ^ m) *
      algebraMap (C i) Ω (D i) ^ m from hq i)
  refine ⟨⟨T,hT,s,m,w,q,fun i => ⟨hw i,?_⟩⟩⟩
  change algebraMap (C i) Ω (q i) = a i *
    algebraMap (C i) Ω (w i ^ m * (∏ b ∈ s, A i b) ^ m * D i ^ m)
  simp only [hq' i,map_mul,map_pow,mul_assoc]

end RPH.SimplePrime
