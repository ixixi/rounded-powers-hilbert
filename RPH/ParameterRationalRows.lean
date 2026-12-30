module

public import RPH.ParameterRationalModel

@[expose] public section


/-! The actual parameter list contains the rational shifts and every
coefficient in the fixed degree box. Only the rational list is used
to select the minimal closure. -/
noncomputable section
open Filter Height RPH.Moving RPH.Projection RPH.Parameters RPH.Series
open RPH.GenericGerms RPH.GenericApplications RPH.GenericLaurent RPH.Bounds
open scoped Classical
namespace RPH.ParameterRational
variable {k p l c D : ℕ} {a : ℕ → Fin k → ℝ} {m : ℕ → ℕ}
    {K : Type} [Field K] [NumberField K]

def data (f : LocalFrame a K) (P : Split (f.W c) p l) (z : ℕ → Fin k → ℤ)
    (m : ℕ → ℕ) (D : ℕ) (Q : ℕ → Family k ℚ) (n : ℕ) :
    Fin p ⊕ ↥(terms k D) → ℚ :=
  Sum.elim (LocalProjection.rationalShift f P.kernel P.rational z (m n)) (fun i => coordinates (Q n) i.val)

theorem shift_row (f : LocalFrame a K) (P : Split (f.W c) p l) (z : ℕ → Fin k → ℤ)
    (m : ℕ → ℕ) (D : ℕ) (Q : ℕ → Family k ℚ) (n : ℕ) (j : Fin p) :
    rows K (data f P z m D Q) n (.inl j) = f.shift P.π c z (m n) j :=
  LocalProjection.rationalShift_eq f P.kernel P.rational z (m n) j

theorem sample (f : LocalFrame a K) (st : FixedST K) (P : Split (f.W c) p l)
    (z : ℕ → Fin k → ℤ) (hm : StrictMono m)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))))
    (Q : ℕ → Family k ℚ) (hd : ∀ n, totalDegree (Q n) ≤ D)
    (hx : ∀ i, Sublinear m (fun n => logHeight₁ (algebraMap ℚ K (coordinates (Q n) i)))) :
    ∃ r : ℕ → ℕ, StrictMono r ∧
      let x := data f P z m D Q ∘ r
      let X := rows K x
      ∃ h₀ : Generic x, ∃ h₁ : Generic X,
        let _ := prime x h₀
        let _ := prime X h₁
        ∃ (ψ : Func x →+* Sequences ℚ) (φ : Func X →+* Sequences K),
          Evaluates x ψ ∧ Evaluates X φ ∧ Countable (Func X) ∧
          GenericIndependence.SmallMap (m ∘ r) φ ∧
          (∀ F, F ≠ 0 → IsUnit (observe f φ P z (m ∘ r) F)) ∧
          ∃ F : Family k (Func x), represents ψ F (Q ∘ r) := by
  let u := data f P z m D Q
  have hu : ∀ i, Sublinear m (fun n => logHeight₁ (rows K u n i)) := by
    rintro (i|i)
    · simp only [u,shift_row]
      exact LocalSmall.shift_field f P.kernel P.rational z hm.tendsto_atTop he i
    · exact hx i.val
  obtain ⟨r,hr,h₀⟩ := minimal_closure u
  let x := u ∘ r
  let X := rows K x
  have hX : ∀ i, Sublinear (m ∘ r) (fun n => logHeight₁ (X n i)) :=
    fun i => (hu i).restrict hr
  have hg := generic_rows f st P z (hm.comp hr) (he.restrict hr) X hX (generic K x h₀)
  obtain ⟨h₁,φ,hφ,hunit⟩ := observed_units f P z (m ∘ r) X hg
  let _ := prime x h₀
  let _ := prime X h₁
  obtain ⟨ψ,hψ⟩ := evaluations x h₀
  refine ⟨r,hr,h₀,h₁,ψ,φ,hψ,hφ,Genericity.countable_field _,
    GenericAlgebraic.parameter_heights X h₁ (hm.comp hr) hX φ hφ,hunit,?_⟩
  exact family ψ (Q ∘ r) (fun n => hd (r n)) (fun i => q x (MvPolynomial.X (.inr i)))
    (fun i => variable_eval x hψ (.inr i))

end RPH.ParameterRational
