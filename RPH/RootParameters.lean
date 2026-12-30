module

public import RPH.GenericAlgebraic
public import RPH.RootSpecialization

@[expose] public section


/-! A finite list generating the actual field of parameters over the
given number field. This is needed to use a projective model. -/
noncomputable section
open Filter Height IntermediateField RPH.Moving RPH.Projection RPH.Parameters
open RPH.GenericGerms RPH.GenericApplications RPH.GenericLaurent RPH.Bounds
open scoped Classical
namespace RPH.Series
variable {k p l c D : ℕ} {a : ℕ → Fin k → ℝ} {m : ℕ → ℕ}
  {K E ι : Type} [Field K] [NumberField K] [Field E]

def FiniteParameters (ρ : K →+* E) : Prop :=
  let _ := ρ.toAlgebra
  (⊤ : IntermediateField K E).FG

omit [NumberField K] in
theorem quotient_parameters [Finite ι] (I : Ideal (MvPolynomial ι K)) [I.IsPrime] :
    let A := MvPolynomial ι K ⧸ I
    let q := (algebraMap A (FractionRing A)).comp (Ideal.Quotient.mk I)
    FiniteParameters (q.comp MvPolynomial.C) := by
  intro A q
  let _ := (q.comp MvPolynomial.C).toAlgebra
  let v := fun i => q (MvPolynomial.X i)
  let T := adjoin K (Set.range v)
  have hp (P : MvPolynomial ι K) : q P ∈ T := by
    induction P using MvPolynomial.induction_on with
    | C a => exact IntermediateField.algebraMap_mem T a
    | add p r hp hr => rw [map_add]; exact add_mem hp hr
    | mul_X p i hp =>
      rw [map_mul]
      exact mul_mem hp (subset_adjoin K (Set.range v) ⟨i,rfl⟩)
  have ha (w : A) : algebraMap A (FractionRing A) w ∈ T := by
    obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective (I := I) w
    exact hp P
  refine IntermediateField.fg_def.mpr ⟨Set.range v,Set.finite_range _,top_unique ?_⟩
  intro x _
  obtain ⟨p,r,_,he⟩ := IsFractionRing.div_surjective A x
  rw [← he]
  exact div_mem (ha p) (ha r)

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
  let σ := algebraMap ℚ K
  let J := ↥(terms k D)
  let x (n : ℕ) (i : J) := coordinates (Q n) i.val
  let X := fun n => Sum.elim (f.shift P.π c z (m n)) (σ ∘ x n)
  have hX : ∀ i, Sublinear m (fun n => logHeight₁ (X n i)) := by
    rintro (i|i)
    · exact LocalSmall.shift_field f P.kernel P.rational z hm.tendsto_atTop he i
    · exact hx i.val
  obtain ⟨r,hr,hg⟩ := generic_subsequence f st P z hm he X hX
  obtain ⟨hx',φ,hφ,hu⟩ := observed_units f P z (m ∘ r) (X ∘ r) hg
  let _ := prime (X ∘ r) hx'
  let A := MvPolynomial (Fin p ⊕ J) K ⧸ equations (X ∘ r)
  let L := FractionRing A
  let q := (algebraMap A L).comp (Ideal.Quotient.mk (equations (X ∘ r)))
  let ρ := q.comp MvPolynomial.C
  have hc (a : K) : φ (ρ a) = emit K (fun _ => a) := by
    change φ (algebraMap A L (Ideal.Quotient.mk (equations (X ∘ r)) (MvPolynomial.C a))) = _
    rw [hφ]
    change emit K (fun n => MvPolynomial.eval ((X ∘ r) n) (MvPolynomial.C a)) = _
    simp only [MvPolynomial.eval_C]
  have hq (i) : φ (q (MvPolynomial.X i)) = emit K (fun n => X (r n) i) := by
    change φ (algebraMap A L (Ideal.Quotient.mk (equations (X ∘ r)) (MvPolynomial.X i))) = _
    rw [hφ]
    change emit K (fun n => MvPolynomial.eval ((X ∘ r) n) (MvPolynomial.X i)) = _
    simp only [MvPolynomial.eval_X,Function.comp_apply]
  refine ⟨r,hr,L,inferInstance,φ,GenericAlgebraic.algebraic _ ?_ φ hφ,
    Genericity.countable_field _,GenericAlgebraic.parameter_heights (X ∘ r) hx'
      (hm.comp hr) (fun i => (hX i).restrict hr) φ hφ,
    ρ,(fun j => q (MvPolynomial.X (.inl j))),quotient_parameters _,hc,
    (fun j => hq (.inl j)),hu,?_⟩
  · rintro (i|i)
    · exact ⟨_,fun n => LocalProjection.rationalShift_eq f P.kernel P.rational z (m (r n)) i⟩
    · exact ⟨fun n => x (r n) i,fun _ => rfl⟩
  have hv (i : J) : ∃ u, smaller σ φ u = ↑(fun n => x (r n) i) :=
    smaller_lift σ φ (x := q (MvPolynomial.X (.inr i))) (hq (.inr i))
  choose v hv using hv
  exact family (smaller σ φ) (Q ∘ r) (fun n => hd (r n)) v hv

end RPH.Series
