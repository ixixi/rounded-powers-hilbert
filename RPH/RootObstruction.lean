module

public import RPH.RootReduction

@[expose] public section


/-! What a counterexample to uniformity would give once genericity for
small parameters is known. It remains to construct a geometric root from
the actual lifts and the regularity of the power pullback. -/
noncomputable section
open Filter Polynomial Height RPH.Parameters RPH.GenericGerms RPH.Bounds RPH.Constants
open scoped Classical
namespace RPH.Series
variable {k D : ℕ} {a : ℕ → Fin k → ℝ} {K : Type} [Field K] [NumberField K]

def Captures (f : LocalFrame a K) : Prop :=
  ∀ c < f.M, ∀ (m : ℕ → ℕ) (z : ℕ → Fin k → ℤ), StrictMono m →
    Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))) →
    ∀ (ι : Type) [Finite ι] (x : ℕ → ι → K),
    (∀ i, Sublinear m (fun n => logHeight₁ (x n i))) →
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ L : Type, ∃ _ : Field L, ∃ φ : L →+* Sequences K,
      dominates φ (fun n => z (f.M*m (r n)+c)) ∧
      ∀ i, ∃ u : L, φ u = emit K (fun n => x (r n) i)

theorem restrict_samples {m : ℕ → ℕ} {z : ℕ → Fin k → ℤ}
    {Q : ℕ → Family k ℚ} {y : ℕ → ℚ} (hs : samples a D m z Q y)
    {r : ℕ → ℕ} (hr : StrictMono r) :
    samples a D (m ∘ r) (z ∘ r) (Q ∘ r) (y ∘ r) :=
  ⟨hs.1.comp hr,hs.2.1.restrict hr,fun _ => hs.2.2.1 _,
    fun i => (hs.2.2.2.1 i).restrict hr,fun _ => hs.2.2.2.2.1 _,
    fun _ => hs.2.2.2.2.2.1 _,fun _ => hs.2.2.2.2.2.2 _⟩

theorem capture_sample {f : LocalFrame a K} (hcap : Captures f)
    {m : ℕ → ℕ} {z : ℕ → Fin k → ℤ} {Q : ℕ → Family k ℚ} {y : ℕ → ℚ}
    (hs : samples a D m z Q y) :
    ∃ c < f.M, ∃ u t : ℕ → ℕ, StrictMono u ∧ StrictMono t ∧
      m ∘ t = (fun n => f.M*u n+c) ∧
      ∃ E : Type, ∃ _ : Field E, ∃ φ : E →+* Sequences ℚ, dominates φ (z ∘ t) ∧
        ∃ F : Family k E, represents φ F (Q ∘ t) := by
  obtain ⟨c,hc,u,r,hu,hr,he⟩ := select_residue hs.1 f.pos
  let w := z ∘ Function.invFun m
  have hw (n) : w (f.M*u n+c) = z (r n) := by
    rw [← congrFun he n]
    exact congrArg z (Function.leftInverse_invFun hs.1.injective _)
  have herr := hs.2.1.restrict hr
  change Sublinear (m ∘ r) (fun n => logErrorAt a ((m ∘ r) n) (z (r n))) at herr
  rw [he] at herr
  let x (n : ℕ) (i : ↥(terms k D)) := algebraMap ℚ K (coordinates (Q (r n)) i.val)
  obtain ⟨s,hs',L,_,ρ,hρ,hx⟩ := hcap c hc u w hu (by simp_rw [hw];exact herr)
    _ x (fun i => sample_parameters hs K hr hu f.pos he i.val)
  refine ⟨c,hc,u ∘ s,r ∘ s,hu.comp hs',hr.comp hs',funext fun n => congrFun he (s n),?_⟩
  simp_rw [hw] at hρ
  exact rational_model ρ (Q ∘ (r ∘ s)) (fun _ => hs.2.2.1 _) (z ∘ (r ∘ s)) hρ hx

theorem countermodel {f : LocalFrame a K} (hcap : Captures f) (hu : ¬ UniformAt a) :
    ∃ (D c : ℕ), c < f.M ∧ ∃ (u : ℕ → ℕ) (z : ℕ → Fin k → ℤ)
      (Q : ℕ → Family k ℚ) (y : ℕ → ℚ), StrictMono u ∧
      samples a D (fun n => f.M*u n+c) z Q y ∧
      ∃ E : Type, ∃ _ : Field E, ∃ φ : E →+* Sequences ℚ, dominates φ z ∧
      ∃ F : Family k E, represents φ F Q ∧ Irreducible (generic F) ∧
      ∀ (C : Type) [Field C] [Algebra E C] [Algebra.IsAlgebraic E C] [IsAlgClosed C]
        (L : Type) [Field L] (ψ : Functions k C →+* L), ClosedImage ψ →
        ∀ w, (generic F).eval₂ (ψ.comp (changeField k (algebraMap E C))) w ≠ 0 := by
  obtain ⟨D,m,z,Q,y,hs⟩ := counterexample (mt uniform_iff_irreducibleAt.mpr hu)
  obtain ⟨c,hc,u,t,hu',ht,he,E,_,φ,hz,F,hF⟩ := capture_sample hcap hs
  have hs' := restrict_samples hs ht
  rw [he] at hs'
  have hi := Eventually.of_forall (f := atTop) hs'.2.2.2.2.2.1
  refine ⟨D,c,hc,u,_,_,_,hu',hs',E,inferInstance,φ,hz,F,hF,generic_irreducible φ hF hi,?_⟩
  intro C _ _ _ _ L _ ψ hc' w
  exact no_pullback φ hF hi (Eventually.of_forall hs'.2.2.2.2.1) hz _
    (Eventually.of_forall hs'.2.2.2.2.2.2) ψ hc' w

end RPH.Series
