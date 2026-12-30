module

public import RPH.OrderedGeometricPath

@[expose] public section


/-! From a path of lifted roots to equality on idempotents in the
localized coordinate algebra. Only one faithful fibre is needed. -/
noncomputable section
open Polynomial
open scoped unitInterval
namespace RPH.Ordered.Geometric
open Family
variable {D B : Type} [CommRing D] [CommRing B] [Algebra D B]
  {s m d : ℕ} {φ : D →+* ℂ} {F : Rule D m} {x : Fin m → B}

def Traverses (F : Rule D m) (φ : D →+* ℂ) : Prop :=
  ∀ a b : Fin m → ℂ, F φ a → F φ b →
    ∃ (ψ : I → D →+* ℂ) (y : I → Fin m → ℂ), (∀ c, Continuous fun u => ψ u c) ∧
      (∀ j, Continuous fun u => y u j) ∧ ψ 0 = φ ∧ ψ 1 = φ ∧ y 0 = a ∧ y 1 = b ∧
      ∀ u, F (ψ u) (y u)

theorem Models.same {ψ : D →+* ℂ} (hx : Models F x) (f : Fiber B ψ) (g : Fiber B φ)
    (e : ψ = φ) (h : f.val ∘ x = g.val ∘ x) : f.val = g.val := by
  subst ψ
  exact congrArg Subtype.val ((hx.fiber φ).injective (Subtype.ext h))

theorem connected [Algebra.Etale D B] [Module.Finite D B] [Nontrivial B]
    (hx : Models F x) (hφ : Function.Injective φ) (ht : Traverses F φ)
    (hc : ∀ {ψ : I → D →+* ℂ} {y : I → Fin m → ℂ},
      (∀ c, Continuous fun u => ψ u c) → (∀ j, Continuous fun u => y u j) →
      ∀ f : ∀ u, Fiber B (ψ u), (∀ u j, (f u).val (x j) = y u j) →
      ∀ a, Continuous fun u => (f u).val a) :
    ConnectedSpace (PrimeSpectrum B) := by
  apply connectedSpace_of_fiber_idempotents hφ
  intro f g e he
  obtain ⟨ψ,y,hψ,hy,h0,h1,ha,hb,hw⟩ := ht _ _ (hx.fiber φ f).property (hx.fiber φ g).property
  let l (u : I) := (hx.fiber (ψ u)).symm ⟨y u,hw u⟩
  have hl (u) : (l u).val ∘ x = y u :=
    congrArg Subtype.val ((hx.fiber (ψ u)).apply_symm_apply ⟨y u,hw u⟩)
  rw [← Models.same hx (l 0) f h0 ((hl 0).trans ha),← Models.same hx (l 1) g h1 ((hl 1).trans hb)]
  exact path_idempotent l (hc hψ hy l (fun u => congrFun (hl u))) he

end RPH.Ordered.Geometric
