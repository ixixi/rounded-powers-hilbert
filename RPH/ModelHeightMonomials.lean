module

public import RPH.ModelHeightProduct
public import RPH.ModelHeightHomogeneous

@[expose] public section


/-! Simultaneously realize all monomials of bounded multidegree on the
same proper model. Each line carries an integral generating family. -/
noncomputable section
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta MvPolynomial
open scoped Classical
namespace RPH.ModelHeight.Family
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {Y : Scheme.{0}} {R Ω E α : Type} [CommRing R] [Field Ω] [Field E]
    {i : sp R ⟶ Y} {ι : R →+* Ω}

def Over (F : Family i ι) (κ : E →+* Ω) : Prop := ∀ b, ∃ z, κ z = F.w b
def Has (F : Family i ι) (w : Ω) : Prop := ∃ b, F.w b = w
variable {F G : Family i ι} {κ : E →+* Ω} {w z : Ω}

theorem Over.product (setup : Setup) (hF : F.Over κ) (hG : G.Over κ) :
    (F.product G setup).Over κ := by
  intro b
  obtain ⟨u,hu⟩ := hF b.1
  obtain ⟨v,hv⟩ := hG b.2
  exact ⟨u*v,show κ (u*v) = F.w b.1 * G.w b.2 by rw [map_mul,hu,hv]⟩

theorem has_one (F : Family i ι) : F.Has 1 := ⟨F.k,F.one⟩

theorem Has.mul (setup : Setup) (hw : F.Has w) (hz : G.Has z) :
    (F.product G setup).Has (w*z) := by
  obtain ⟨b,rfl⟩ := hw
  obtain ⟨c,rfl⟩ := hz
  exact ⟨(b,c),rfl⟩

variable (setup : Setup) (hF : F.Over κ)

include setup hF in
theorem powers (N : ℕ) :
    ∃ G : Family i ι, G.Over κ ∧ ∀ w, F.Has w → ∀ n ≤ N, G.Has (w^n) := by
  induction N with
  | zero =>
    refine ⟨F,hF,?_⟩
    intro w _ n hn
    rw [Nat.eq_zero_of_le_zero hn,pow_zero]
    exact F.has_one
  | succ N ih =>
    obtain ⟨G,hG,h⟩ := ih
    refine ⟨G.product F setup,hG.product setup hF,?_⟩
    intro w hw n hn
    cases n with
    | zero => rw [pow_zero]; exact has_one _
    | succ n =>
      rw [pow_succ]
      exact Has.mul setup (h w hw n (Nat.le_of_succ_le_succ hn)) hw

include setup hF in
theorem monomials (x : α → Ω) (hx : ∀ j, F.Has (x j)) (N : ℕ) (T : Finset α) :
    ∃ G : Family i ι, G.Over κ ∧ ∀ d : α →₀ ℕ, (∀ j, d j ≤ N) →
      G.Has (∏ j ∈ T, x j ^ d j) := by
  obtain ⟨P,hP,h⟩ := powers setup hF N
  induction T using Finset.induction_on with
  | empty => exact ⟨F,hF,fun _ _ => by rw [Finset.prod_empty]; exact F.has_one⟩
  | @insert j T hj ih =>
    obtain ⟨G,hG,h'⟩ := ih
    refine ⟨P.product G setup,hP.product setup hG,?_⟩
    intro d hd
    rw [Finset.prod_insert hj]
    exact Has.mul setup (h _ (hx j) _ (hd j)) (h' d hd)

end RPH.ModelHeight.Family
