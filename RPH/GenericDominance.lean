module

public import RPH.GenericFields
public import RPH.SeriesSpec

@[expose] public section


/-! Genericity at the original integer tuple, used by the root model. -/
noncomputable section
open NumberField Height Filter Module RPH.Projection RPH.Parameters RPH.Laurent RPH.Moving
open RPH.GenericGerms RPH.GenericBounds RPH.GenericObservations RPH.GenericLaurent
open RPH.GenericBack RPH.GenericFields RPH.GenericApplications RPH.Series
open scoped Classical
namespace RPH.GenericDominance
variable {k p l c : ℕ} {K E ι : Type} [Field K] [NumberField K] [Field E]
    {a : ℕ → Fin k → ℝ} (f : LocalFrame a K) {m : ℕ → ℕ}

theorem factor (P : Split (f.W c) p l) (ρ : K →+* E)
    (φ : E →+* Sequences K) (hφ : ∀ a, φ (ρ a) = emit K (fun _ => a))
    (z : ℕ → Fin k → ℤ) (m : ℕ → ℕ) (b : Fin p → E)
    (hb : ∀ j, φ (b j) = emit K (fun n => f.shift P.π c z (m n) j)) :
    zEval φ (fun n => z (f.M*m n+c)) =
      (observe f φ P z m).comp (substitution f P ρ b) := by
  apply MvPolynomial.ringHom_ext
  · intro u
    rw [zEval,RingHom.comp_apply,mv_C,RingHom.comp_apply,substitution,MvPolynomial.eval₂Hom_C,
      observe,eval_constant]
    generalize φ u = t
    exact Germ.inductionOn t fun y => Germ.coe_eq.mpr
      (Eventually.of_forall fun n => MvPolynomial.eval_C (y n))
  · intro i
    rw [zEval,RingHom.comp_apply,mv_X,RingHom.comp_apply,substitution,MvPolynomial.eval₂Hom_X',
      observe_coordinates f P ρ φ hφ z m b hb]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun n => MvPolynomial.eval_X _)

theorem dominated [Countable E] (P : Split (f.W c) p l) (ρ : K →+* E)
    (φ : E →+* Sequences K) (hφ : ∀ a, φ (ρ a) = emit K (fun _ => a))
    (z : ℕ → Fin k → ℤ) (m : ℕ → ℕ) (b : Fin p → E)
    (hb : ∀ j, φ (b j) = emit K (fun n => f.shift P.π c z (m n) j))
    (h : f.GoodAt c) (hu : ∀ F, F ≠ 0 → IsUnit (observe f φ P z m F)) :
    dominates φ (fun n => z (f.M*m n+c)) := by
  intro q
  rw [factor f P ρ φ hφ z m b hb,RingHom.comp_apply]
  exact hu _ ((map_ne_zero_iff _ (GenericFields.injective f P ρ b h)).mpr
    (nonZeroDivisors.ne_zero q.property))

theorem with_shift [Finite ι] (P : Split (f.W c) p l) (z : ℕ → Fin k → ℤ)
    (m : ℕ → ℕ) (h : f.GoodAt c) (x : ℕ → ι → K)
    (hg : GenericRows f P z m (fun n => Sum.elim (f.shift P.π c z (m n)) (x n))) :
    ∃ L : Type, ∃ _ : Field L, ∃ φ : L →+* Sequences K,
      dominates φ (fun n => z (f.M*m n+c)) ∧
      ∀ i, ∃ u : L, φ u = emit K (fun n => x n i) := by
  let X := fun n => Sum.elim (f.shift P.π c z (m n)) (x n)
  obtain ⟨hx,φ,hφ,hu⟩ := observed_units f P z m X hg
  let _ := prime X hx
  let A := MvPolynomial (Fin p ⊕ ι) K ⧸ equations X
  let L := FractionRing A
  let _ : Countable L := Genericity.countable_field (equations X)
  let q : MvPolynomial (Fin p ⊕ ι) K →+* L :=
    (algebraMap A _).comp (Ideal.Quotient.mk (equations X))
  let ρ := q.comp MvPolynomial.C
  have hc (a : K) : φ (ρ a) = emit K (fun _ => a) := by
    change φ (algebraMap A L (Ideal.Quotient.mk (equations X) (MvPolynomial.C a))) = _
    rw [hφ]
    change emit K (fun n => MvPolynomial.eval (X n) (MvPolynomial.C a)) = _
    simp only [MvPolynomial.eval_C]
  have hq (i) : φ (q (MvPolynomial.X i)) = emit K (fun n => X n i) := by
    change φ (algebraMap A L (Ideal.Quotient.mk (equations X) (MvPolynomial.X i))) = _
    rw [hφ]
    change emit K (fun n => MvPolynomial.eval (X n) (MvPolynomial.X i)) = _
    simp only [MvPolynomial.eval_X]
  exact ⟨L,inferInstance,φ,dominated f P ρ φ hc z m (fun j => q (MvPolynomial.X (.inl j)))
    (fun j => hq (.inl j)) h hu,fun i => ⟨_,hq (.inr i)⟩⟩

theorem small_parameters [Finite ι] (st : FixedST K) (h : f.GoodAt c)
    (P : Split (f.W c) p l) (z : ℕ → Fin k → ℤ) (hm : StrictMono m)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))))
    (x : ℕ → ι → K) (hx : ∀ i, Sublinear m (fun n => logHeight₁ (x n i))) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ L : Type, ∃ _ : Field L, ∃ φ : L →+* Sequences K,
      dominates φ (fun n => z (f.M*m (r n)+c)) ∧
      ∀ i, ∃ u : L, φ u = emit K (fun n => x (r n) i) := by
  let X := fun n => Sum.elim (f.shift P.π c z (m n)) (x n)
  have hX : ∀ i, Sublinear m (fun n => logHeight₁ (X n i)) := by
    rintro (i|i)
    · exact LocalSmall.shift_field f P.kernel P.rational z hm.tendsto_atTop he i
    · exact hx i
  obtain ⟨r,hr,hg⟩ := generic_subsequence f st P z hm he X hX
  exact ⟨r,hr,with_shift f P z (m ∘ r) h (x ∘ r) hg⟩

end RPH.GenericDominance

