module

public import RPH.ModelHeightPolynomial
public import RPH.ModelHeightGenerated

@[expose] public section


/-! Append a cleared polynomial equation to an integral generating
family and retain every power needed for local pole cancellation. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta MvPolynomial
open RPH.Projection RPH.Laurent RPH.Series
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Family.ft
variable {Y : Scheme.{0}} {R K E Ω α : Type} [CommRing R] [Field K] [NumberField K]
    [Field E] [Field Ω] [Fintype α]
namespace Family
variable {i : sp R ⟶ Y} {ι : R →+* Ω} {κ : E →+* Ω} (F : Family i ι)

def adjoin (s : Γ(F.H,⊤)) (z : Ω)
    (h : Ratio (spMap ι ≫ i) (F.s F.k) s z) : Family i ι where
  H := F.H
  line := F.line
  I := Option F.I
  s := fun b => Option.elim b s F.s
  gen := by
    intro y
    obtain ⟨j,hj⟩ := F.gen y
    exact ⟨some j,hj⟩
  k := some F.k
  frame := F.frame
  w := fun b => Option.elim b z F.w
  one := F.one
  ratio := by
    intro b
    cases b with
    | none => exact h
    | some b => exact F.ratio b

theorem adjoin_over (hF : F.Over κ) (s : Γ(F.H,⊤)) (e : E)
    (h : Ratio (spMap ι ≫ i) (F.s F.k) s (κ e)) :
    (F.adjoin s _ h).Over κ := by
  intro b
  change Option F.I at b
  cases b with
  | none => exact ⟨e,rfl⟩
  | some j => exact hF j

theorem augment (hF : F.Over κ) (setup : Setup) {G : Family i ι}
    (hG : G.Over κ) (z : Ω) (h : G.Has z) (m : ℕ) :
    ∃ S : Family i ι, S.Over κ ∧ S.Has z ∧ ∀ j, S.Has ((F.w j)^m) := by
  obtain ⟨P,hP,h'⟩ := powers setup hF m
  refine ⟨P.product G setup,hP.product setup hG,?_,?_⟩
  · simpa only [one_mul] using Has.mul setup P.has_one h
  · intro j
    have ha := h' (F.w j) ⟨j,rfl⟩ m le_rfl
    simpa only [mul_one] using Has.mul setup ha G.has_one
end Family

namespace Cover
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K}
    {P : Split (f.W c) p l} [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω}
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))
variable (V : Cover f P ρ η) (M : Arithmetic V.π)
    (F : Family (V.i ≫ M.j) V.ι) (setup : Setup)

theorem field_model :
    (spMap V.ι ≫ V.i ≫ M.j) ≫ M.base =
      spMap ((RingHom.comp κ₀ ρ).comp (algebraMap (𝓞 K) K)) := by
  rw [Category.assoc,Category.assoc,M.genericFibre.w,← Category.assoc V.i V.π,V.hi,← Category.assoc]
  simp only [spMap,← Spec.map_comp,← CommRingCat.ofHom_comp]
  rw [show V.ι.comp (algebraMap K V.R) = RingHom.comp κ₀ ρ from RingHom.ext V.hc]

include setup in
theorem arithmetic_form (hF : F.Over κ₀) (x : α → E) (hx : ∀ j, F.Has (κ₀ (x j))) :
    let _ := ρ.toAlgebra
    ∀ (b : BaseForm K x) (n : ℕ), ∃ (G : Family (V.i ≫ M.j) V.ι) (c : K),
      c ≠ 0 ∧ G.Over κ₀ ∧ G.Has (κ₀ (ρ c * aeval x b.P)) ∧ ∀ j, G.Has ((F.w j)^n) := by
  intro _ b n
  obtain ⟨B,hB,c,hc,s,hs⟩ := Family.polynomial setup M.base hF (V.field_model M) hx b
  let G := B.adjoin s _ hs
  have hG : G.Over κ₀ := B.adjoin_over hB s _ hs
  have hg : G.Has (κ₀ (ρ c * aeval x b.P)) := ⟨none,rfl⟩
  obtain ⟨S,hS,h₁,h₂⟩ := F.augment hF setup hG _ hg n
  exact ⟨S,c,hc,hS,h₁,h₂⟩

end Cover
end RPH.ModelHeight
