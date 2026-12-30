module

public import RPH.ParameterRationalExpansion
public import RPH.ParameterRationalSample
public import RPH.RootArithmetic

@[expose] public section


/-! The rational-closure route in the exclusion of rational roots.
The geometric inputs are the same ones as in the original application. -/
noncomputable section
open Filter RPH.Moving RPH.Parameters RPH.Series RPH.Projection RPH.Bounds
open scoped Classical
namespace RPH.ParameterRational

variable {k D : ℕ} {a : ℕ → Fin k → ℝ} {K : Type} [Field K] [NumberField K]

theorem irreducible {ι : Type} (x : ℕ → ι → ℚ) [(equations x).IsPrime]
    {ψ : Func x →+* Sequences ℚ} {F : Family k (Func x)} {Q : ℕ → Family k ℚ}
    (h : represents ψ F Q) (hi : ∀ᶠ n in atTop, Irreducible (RPH.generic (Q n))) :
    Irreducible (RPH.generic F) :=
  generic_irreducible ψ h hi

theorem no_samples (f : LocalFrame a K) (st : FixedST K) (hg : f.Good)
    (reg : RegularAfterPower f) (et : LiftEtaleAt f) (sp : EtaleSplits f.s)
    {m : ℕ → ℕ} {z : ℕ → Fin k → ℤ} {Q : ℕ → Family k ℚ} {y : ℕ → ℚ}
    (hs : samples a D m z Q y) : False := by
  obtain ⟨c,hc,u,r,hu,hr,he⟩ := select_residue hs.1 f.pos
  let w := z ∘ Function.invFun m
  have hw : z ∘ r = fun n => w (f.M*u n+c) := by
    funext n
    rw [← congrFun he n]
    exact congrArg z (Function.leftInverse_invFun hs.1.injective _).symm
  have hs₁ := restrict_samples hs hr
  rw [he,hw] at hs₁
  obtain ⟨p,l,_,_,⟨P⟩⟩ := LocalProjection.frame_coordinates f c
  obtain ⟨s,hs₂,E,_,φ,ha,_,hφ,ρ,b,hfg,hρ,hb,hobs,F,hF⟩ :=
    ParameterRational.sample_field f st P w hu hs₁.2.1 (Q ∘ r) hs₁.2.2.1
      (fun i => sample_parameters hs K hr hu f.pos he i)
  exact Series.contradiction f reg et sp hc (hg c hc) P w (u ∘ s) (hu.comp hs₂)
    (restrict_samples hs₁ hs₂) ρ φ hfg hρ hφ ha b hb hobs F hF

theorem irreducible_roots (f : LocalFrame a K) (st : FixedST K) (hg : f.Good)
    (reg : RegularAfterPower f) (et : LiftEtaleAt f) (sp : EtaleSplits f.s) :
    IrreducibleRootsAt a := by
  by_contra h
  obtain ⟨_,_,_,_,_,hs⟩ := counterexample h
  exact ParameterRational.no_samples f st hg reg et sp hs

end RPH.ParameterRational
