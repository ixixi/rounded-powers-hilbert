module

public import RPH.ParameterRationalRows

@[expose] public section


/-! The sampling interface of the rational-root proof, now obtained
from the minimal closure over the rationals and the finite extension
of its constants. -/
noncomputable section
open Filter Height RPH.Moving RPH.Projection RPH.Parameters RPH.Series
open RPH.GenericGerms RPH.GenericLaurent RPH.Bounds
open scoped Classical
namespace RPH.ParameterRational
variable {k p l c D : ℕ} {a : ℕ → Fin k → ℝ} {m : ℕ → ℕ}
    {K : Type} [Field K] [NumberField K]

theorem sample_field (f : LocalFrame a K) (st : FixedST K) (P : Split (f.W c) p l)
    (z : ℕ → Fin k → ℤ) (hm : StrictMono m)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))))
    (Q : ℕ → Family k ℚ) (hd : ∀ n, totalDegree (Q n) ≤ D)
    (hx : ∀ i, Sublinear m (fun n => logHeight₁ (algebraMap ℚ K (coordinates (Q n) i)))) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ L : Type, ∃ _ : Field L, ∃ φ : L →+* Sequences K,
      Algebra.IsAlgebraic (descended (algebraMap ℚ K) φ) L ∧
      Countable L ∧ GenericIndependence.SmallMap (m ∘ r) φ ∧
      ∃ (ρ : K →+* L) (b : Fin p → L), FiniteParameters ρ ∧
        (∀ a, φ (ρ a) = emit K (fun _ => a)) ∧
        (∀ j, φ (b j) = emit K (fun n => f.shift P.π c z (m (r n)) j)) ∧
        (∀ F, F ≠ 0 → IsUnit (observe f φ P z (m ∘ r) F)) ∧
        ∃ F, represents (smaller (algebraMap ℚ K) φ) F (Q ∘ r) := by
  obtain ⟨r,hr,h₀,h₁,ψ,φ,hψ,hφ,hc,hs,hu,F,hF⟩ := sample f st P z hm he Q hd hx
  let x := data f P z m D Q ∘ r
  let X := rows K x
  let _ := prime x h₀
  let _ := prime X h₁
  obtain ⟨_,hf,e,_,he'⟩ := model hψ hφ
  refine ⟨r,hr,Func X,inferInstance,φ,inferInstance,hc,hs,const X,
    (fun j => q X (MvPolynomial.X (.inl j))),quotient_parameters _,const_eval X hφ,
    ?_,hu,_,transport e he' hF⟩
  intro j
  exact (variable_eval X hφ (.inl j)).trans (congrArg (emit K)
    (funext fun n => shift_row f P z m D Q (r n) j))

end RPH.ParameterRational
