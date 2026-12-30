module

public import RPH.Genericity

@[expose] public section


/-! The parameter and Laurent-ring interface of genericity. -/
noncomputable section
open NumberField Height Filter Module RPH.Projection RPH.Moving RPH.Parameters
open RPH.GenericBox RPH.GenericTranslation RPH.GenericGerms RPH.GenericBounds
open RPH.Genericity RPH.Laurent
open scoped Classical Topology
namespace RPH.GenericApplications
variable {k p l c : ℕ} {K ι : Type} [Field K] [NumberField K]
    {a : ℕ → Fin k → ℝ} (f : LocalFrame a K) {m : ℕ → ℕ}

def GenericRows (P : Split (f.W c) p l) (z : ℕ → Fin k → ℤ) (m : ℕ → ℕ)
    (x : ℕ → ι → K) : Prop :=
  ∃ h : Generic x,
    let _ := prime x h
    let E := FractionRing (MvPolynomial ι K ⧸ equations x)
    ∃ φ : E →+* Sequences K,
      (∀ Q : MvPolynomial ι K, φ (algebraMap _ _ (Ideal.Quotient.mk (equations x) Q)) = ev x Q) ∧
      ∀ F : RingOf E f.s l, F ≠ 0 →
        ∀ y : Exponent f.s l → ℕ → K, (∀ i ∈ F.coeff.support, φ (F.coeff i) = emit K (y i)) →
          ∀ᶠ n in atTop, ∑ i ∈ F.coeff.support,
            y i n * mon (atT f (m n)) (atZ f P z (m n)) i ≠ 0

theorem generic_rows [Finite ι] (st : FixedST K)
    (P : Split (f.W c) p l) (z : ℕ → Fin k → ℤ) (hm : StrictMono m)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))))
    (x : ℕ → ι → K) (hx : ∀ i, Sublinear m (fun n => logHeight₁ (x n i)))
    (h : Generic x) : GenericRows f P z m x := by
  refine ⟨h,?_⟩
  intro _ _
  obtain ⟨φ,hφ,hne⟩ := parameter_nonzero f st P z hm he x hx h
  exact ⟨φ,hφ,fun F hF => hne F.coeff (fun e => hF (AddMonoidAlgebra.ext e))⟩

theorem generic_subsequence [Finite ι] (st : FixedST K)
    (P : Split (f.W c) p l) (z : ℕ → Fin k → ℤ) (hm : StrictMono m)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))))
    (x : ℕ → ι → K) (hx : ∀ i, Sublinear m (fun n => logHeight₁ (x n i))) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ GenericRows f P z (m ∘ r) (x ∘ r) := by
  obtain ⟨r,hr,h⟩ := minimal_closure x
  exact ⟨r,hr,generic_rows f st P z (hm.comp hr) (he.restrict hr)
    (x ∘ r) (fun i => (hx i).restrict hr) h⟩

theorem tuple_small [Fintype ι] (x : ℕ → ι → K)
    (h : Sublinear m (fun n => logHeight (fun i : Option ι => i.elim 1 (x n)))) (i : ι) :
    Sublinear m (fun n => logHeight₁ (x n i)) := by
  apply h.mono (fun _ => by positivity)
  intro n
  rw [logHeight₁_eq_logHeight]
  have e : (fun j : Option ι => j.elim 1 (x n)) ∘ ![some i,none] = ![x n i,1] := by
    funext j; fin_cases j <;> rfl
  rw [← e]
  exact logHeight_comp_le _ _

theorem shifted_parameters [Fintype ι] (st : FixedST K)
    (P : Split (f.W c) p l) (z : ℕ → Fin k → ℤ) (hm : StrictMono m)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))))
    (x : ℕ → ι → K)
    (hx : Sublinear m (fun n => logHeight (fun i : Option ι => i.elim 1 (x n)))) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ GenericRows f P z (m ∘ r)
      (fun n => Sum.elim (f.shift P.π c z (m (r n))) (x (r n))) := by
  apply generic_subsequence f st P z hm he (fun n => Sum.elim (f.shift P.π c z (m n)) (x n))
  rintro (i|i)
  · exact LocalSmall.shift_field f P.kernel P.rational z hm.tendsto_atTop he i
  · exact tuple_small x hx i

end RPH.GenericApplications

