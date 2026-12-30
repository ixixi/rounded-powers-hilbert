module

public import RPH.RegularReflect

@[expose] public section


/-! Equivalence of the condition in a residue class with the recovered
chart criterion for any prescribed translation. -/
noncomputable section
open IntermediateField RPH.Constants RPH.Projection RPH.GeometricField
namespace RPH.RegularConstants

variable {k p l c N : ℕ} {K F : Type} [Field K] [NumberField K] [Field F]
  {a : ℕ → Fin k → ℝ} (f : LocalFrame a K) (P : Split (f.W c) p l)

def psiTest (ρ : K →+* F) (b : Fin p → F) (N : ℕ) : Prop :=
  let B := Functions l F
  let A := Functions f.s B
  let _ : Algebra F A := ((algebraMap B A).comp (algebraMap F B)).toAlgebra
  AlgebraicIndependent F (psi f P ρ b N) ∧
  RelClosed (adjoin F (Set.range (psi f P ρ b N))) A

theorem psi_iff (b : Fin p → ℂ) :
    f.GoodAt c ↔ ∀ N : ℕ, 0 < N → psiTest f P f.incl.toRingHom b N := by
  refine ⟨fun h _ hn => psi_regular f P h f.incl.toRingHom b hn,?_⟩
  intro h
  rw [one_projectionAt f c P]
  intro n hn
  let B := Functions l ℂ
  let ι := algebraMap ℂ B
  let σ := f.incl.toRingHom
  let Y := Image.overFieldAt f P.π c n (RingHom.id K)
  have he : (fun j => changeField f.s (ι.comp σ) (Y j)) =
      Image.overFieldAt f P.π c n (ι.comp σ) := by
    funext j
    simp only [Y,Image.overFieldAt,Image.coordinatesAt,Image.laurent_generic,
      map_sum,map_mul,map_prod,change_scalar,map_zpow₀,map_pow,RingHom.id_apply]
    simp only [show ∀ j : Fin f.s, changeField f.s (ι.comp σ) (pol (MvPolynomial.X j)) =
      pol (MvPolynomial.X j) from fun j => by rw [change_pol,MvPolynomial.map_X]]
  rw [← map_pullbackAt f P.π c n]
  exact reflect P σ ι b Y (Image.overFieldAt f P.π c n (ι.comp σ)) he
    (GenericCoordinate.free ℂ l) (h n hn).1 (h n hn).2

theorem psi_all :
    f.GoodAt c ↔ ∀ (F : Type) [Field F] (ρ : K →+* F) (b : Fin p → F) (n : ℕ),
      0 < n → psiTest f P ρ b n := by
  refine ⟨fun h F _ ρ b n hn => psi_regular f P h ρ b hn,?_⟩
  exact fun H => (psi_iff f P 0).mpr (H ℂ f.incl.toRingHom 0)

end RPH.RegularConstants

