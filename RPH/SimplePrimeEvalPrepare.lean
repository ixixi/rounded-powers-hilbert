module

public import RPH.SimplePrimeEvalFamily

@[expose] public section


/-! Select one minimal parameter closure for the shift and all coefficients.
The resulting polynomial represents the full value after Laurent substitution. -/
noncomputable section
open Filter NumberField Height RPH.Projection RPH.Parameters RPH.Series RPH.Bounds
open RPH.GenericGerms RPH.GenericBack RPH.GenericLaurent RPH.GenericIndependence
open scoped Classical
namespace RPH.SimplePrime
variable {k p l c D : ℕ} {a : ℕ → Fin k → ℝ} {K : Type} [Field K] [NumberField K]
  (f : LocalFrame a K) (P : Split (f.W c) p l) (z : ℕ → Fin k → ℤ)
  (G : ℕ → MvPolynomial (Fin k) ℤ)

theorem observe_integer {m : ℕ → ℕ} {E : Type} [Field E]
    (ρ : K →+* E) (φ : E →+* Sequences K) (hφ : ∀ a, φ (ρ a) = emit K (fun _ => a))
    (b : Fin p → E) (hb : ∀ j, φ (b j) = emit K (fun n => f.shift P.π c z (m n) j))
    (F : Params k E)
    (hF : mv k φ F = ↑(fun n => MvPolynomial.map (algebraMap ℤ K) (G (f.M*m n+c)))) :
    emit K (fun n => (MvPolynomial.eval (z (f.M*m n+c)) (G (f.M*m n+c)) : K)) =
      observe f φ P z m (substitution f P ρ b F) := by
  rw [← RingHom.comp_apply,← GenericDominance.factor f P ρ φ hφ z m b hb,
    zEval,RingHom.comp_apply,hF]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun n =>
    MvPolynomial.map_eval (algebraMap ℤ K) (z (f.M*m n+c)) (G (f.M*m n+c)))

theorem prepare_family (he : Sublinear id (fun n => logErrorAt a n (z n)))
    (hd : ∀ n, (G n).totalDegree ≤ D)
    (hsq : ∀ n, Squarefree (MvPolynomial.map (algebraMap ℤ K) (G n)))
    (hx : ∀ i, Sublinear id (fun n => Real.log (max |((G n).coeff i : ℝ)| 1)))
    {m : ℕ → ℕ} (hm : StrictMono m) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ E : Type, ∃ _ : Field E, ∃ _ : Countable E,
    ∃ (ρ : K →+* E) (φ : E →+* Sequences K), FiniteParameters ρ ∧
    (∀ a, φ (ρ a) = emit K (fun _ => a)) ∧ SmallMap (m ∘ r) φ ∧
    ∃ (b : Fin p → E) (F : Params k E), Squarefree F ∧
    emit K (fun n => (MvPolynomial.eval (z (f.M*m (r n)+c)) (G (f.M*m (r n)+c)) : K)) =
      observe f φ P z (m ∘ r) (substitution f P ρ b F) := by
  let J := ↥(box k D)
  let g (n : ℕ) := MvPolynomial.map (algebraMap ℤ K) (G (f.M*m n+c))
  let X := fun n => Sum.elim (f.shift P.π c z (m n)) (fun i : J => (g n).coeff i.val)
  have ht : StrictMono (fun n => f.M*m n+c) :=
    fun _ _ h => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (hm h) f.pos) _
  have hX : ∀ i, Sublinear m (fun n => logHeight₁ (X n i)) := by
    rintro (i|i)
    · exact LocalSmall.shift_field f P.kernel P.rational z hm.tendsto_atTop (he.restrict ht) i
    · exact coeff_height K hx f.pos hm c i.val
  obtain ⟨r,hr,hg⟩ := minimal_closure X
  let _ := prime (X ∘ r) hg
  obtain ⟨φ,hφ⟩ := generic_field (X ∘ r) hg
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
  have hbox : ∀ n, ((g ∘ r) n).support ⊆ box k D := fun _ => integer_box K (hd _)
  obtain ⟨F,hF⟩ := mv_from_box φ (g ∘ r) hbox (fun i => q (MvPolynomial.X (.inr i)))
    (fun i => hq (.inr i))
  let b (j : Fin p) := q (MvPolynomial.X (.inl j))
  refine ⟨r,hr,L,inferInstance,Genericity.countable_field _,ρ,φ,quotient_parameters _,hc,
    GenericAlgebraic.parameter_heights (X ∘ r) hg (hm.comp hr) (fun i => (hX i).restrict hr)
      φ hφ,b,F,mv_squarefree φ hF (Eventually.of_forall fun _ => hsq _),?_⟩
  exact observe_integer f P z G (m := m ∘ r) ρ φ hc b (fun j => hq (.inl j)) F hF

end RPH.SimplePrime
