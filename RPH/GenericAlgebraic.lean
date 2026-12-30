module

public import RPH.GenericDominance
public import RPH.RationalGerms

@[expose] public section


/-! With rational parameters the larger field is algebraic over the
subfield of rational-valued germs. -/
noncomputable section
open NumberField Height Filter Module RPH.Projection RPH.Parameters RPH.Laurent RPH.Moving
open RPH.GenericGerms RPH.GenericApplications RPH.GenericLaurent RPH.Series
open scoped Classical
namespace RPH.GenericAlgebraic
variable {k p l c : ℕ} {K ι : Type} [Field K] [NumberField K]
    {a : ℕ → Fin k → ℝ} (f : LocalFrame a K) {m : ℕ → ℕ}

theorem algebraic (x : ℕ → ι → K)
    (hx : ∀ i, ∃ y : ℕ → ℚ, ∀ n, algebraMap ℚ K (y n) = x n i) [(equations x).IsPrime]
    (φ : FractionRing (MvPolynomial ι K ⧸ equations x) →+* Sequences K)
    (hφ : ∀ Q : MvPolynomial ι K,
      φ (algebraMap _ _ (Ideal.Quotient.mk (equations x) Q)) = ev x Q) :
    Algebra.IsAlgebraic (descended (algebraMap ℚ K) φ)
      (FractionRing (MvPolynomial ι K ⧸ equations x)) := by
  let A := MvPolynomial ι K ⧸ equations x
  let L := FractionRing A
  let q : MvPolynomial ι K →+* L := (algebraMap A _).comp (Ideal.Quotient.mk (equations x))
  let ρ := q.comp MvPolynomial.C
  let _ : CharZero L := by
    constructor
    intro i j h
    exact Nat.cast_injective (R := K) (ρ.injective (by simpa only [map_natCast] using h))
  let D := descended (algebraMap ℚ K) φ
  let T := algebraicClosure D L
  have hx' (i : ι) : q (MvPolynomial.X i) ∈ D := by
    obtain ⟨y,hy⟩ := hx i
    change φ (q (MvPolynomial.X i)) ∈ (point (algebraMap ℚ K)).range
    refine ⟨emit ℚ y,?_⟩
    rw [show φ (q (MvPolynomial.X i)) = ev x (MvPolynomial.X i) from hφ _]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun n =>
      (hy n).trans (MvPolynomial.eval_X _).symm)
  have hc (a : K) : ρ a ∈ T := by
    exact mem_algebraicClosure_iff.mpr ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).ringHom_of_comp_eq
      (algebraMap ℚ D) ρ (algebraMap ℚ D).injective (Subsingleton.elim _ _))
  have hm (P : MvPolynomial ι K) : q P ∈ T := by
    induction P using MvPolynomial.induction_on with
    | C a => exact hc a
    | add p r hp hr => rw [map_add]; exact add_mem hp hr
    | mul_X p i hp =>
      rw [map_mul]
      exact mul_mem hp (IntermediateField.algebraMap_mem T (⟨_,hx' i⟩ : D))
  have hA (p : A) : algebraMap A L p ∈ T := by
    obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective (I := equations x) p
    exact hm P
  constructor
  intro a
  obtain ⟨b,d,_,h⟩ := IsFractionRing.div_surjective A a
  rw [← h]
  exact mem_algebraicClosure_iff.mp (div_mem (hA b) (hA d))

theorem parameter_heights (x : ℕ → ι → K) (hx : Generic x) [(equations x).IsPrime]
    (hm : StrictMono m) (hs : ∀ i, Sublinear m (fun n => logHeight₁ (x n i)))
    (φ : FractionRing (MvPolynomial ι K ⧸ equations x) →+* Sequences K)
    (hφ : ∀ Q : MvPolynomial ι K,
      φ (algebraMap _ _ (Ideal.Quotient.mk (equations x) Q)) = ev x Q) :
    GenericIndependence.SmallMap m φ := by
  intro a y hy
  let A := MvPolynomial ι K ⧸ equations x
  obtain ⟨p,q,hq,he⟩ := IsFractionRing.div_surjective A a
  have hn := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := FractionRing A) hq
  obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective (I := equations x) p
  obtain ⟨Q,rfl⟩ := Ideal.Quotient.mk_surjective (I := equations x) q
  have hQ : Q ∉ equations x := fun he =>
    hn (by rw [Ideal.Quotient.eq_zero_iff_mem.mpr he,map_zero])
  have he' := congrArg φ ((div_eq_iff hn).mp he)
  rw [map_mul,hφ,hφ,hy] at he'
  have heq : ∀ᶠ n in atTop,
      MvPolynomial.eval (x n) P = y n * MvPolynomial.eval (x n) Q := Germ.coe_eq.mp he'
  apply Tendsto.congr' _ (fraction_height x hm hs P Q)
  filter_upwards [heq,hx Q hQ] with n e hn
  rw [e,mul_div_cancel_right₀ _ hn]

theorem rational_parameters [Finite ι] (st : FixedST K) (h : f.GoodAt c)
    (P : Split (f.W c) p l) (z : ℕ → Fin k → ℤ) (hm : StrictMono m)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))))
    (x : ℕ → ι → ℚ)
    (hx : ∀ i, Sublinear m (fun n => logHeight₁ (algebraMap ℚ K (x n i)))) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ L : Type, ∃ _ : Field L, ∃ φ : L →+* Sequences K,
      dominates φ (fun n => z (f.M*m (r n)+c)) ∧
      (∀ i, ∃ u : L, φ u = emit K (fun n => algebraMap ℚ K (x (r n) i))) ∧
      Algebra.IsAlgebraic (descended (algebraMap ℚ K) φ) L ∧
      Countable L ∧ GenericIndependence.SmallMap (m ∘ r) φ ∧
      ∃ (ρ : K →+* L) (b : Fin p → L),
        (∀ a, φ (ρ a) = emit K (fun _ => a)) ∧
        (∀ j, φ (b j) = emit K (fun n => f.shift P.π c z (m (r n)) j)) ∧
        ∀ F, F ≠ 0 → IsUnit (observe f φ P z (m ∘ r) F) := by
  let X := fun n => Sum.elim (f.shift P.π c z (m n)) (algebraMap ℚ K ∘ x n)
  have hX : ∀ i, Sublinear m (fun n => logHeight₁ (X n i)) := by
    rintro (i|i)
    · exact LocalSmall.shift_field f P.kernel P.rational z hm.tendsto_atTop he i
    · exact hx i
  obtain ⟨r,hr,hg⟩ := generic_subsequence f st P z hm he X hX
  obtain ⟨hx',φ,hφ,hu⟩ := observed_units f P z (m ∘ r) (X ∘ r) hg
  let _ := prime (X ∘ r) hx'
  let A := MvPolynomial (Fin p ⊕ ι) K ⧸ equations (X ∘ r)
  let L := FractionRing A
  let _ : Countable L := Genericity.countable_field (equations (X ∘ r))
  let q : MvPolynomial (Fin p ⊕ ι) K →+* L :=
    (algebraMap A _).comp (Ideal.Quotient.mk (equations (X ∘ r)))
  let ρ := q.comp MvPolynomial.C
  have hc (a : K) : φ (ρ a) = emit K (fun _ => a) := by
    change φ (algebraMap A L (Ideal.Quotient.mk (equations (X ∘ r)) (MvPolynomial.C a))) = _
    rw [hφ]
    change emit K (fun n => MvPolynomial.eval ((X ∘ r) n) (MvPolynomial.C a)) = _
    simp only [MvPolynomial.eval_C]
  have hq (i) : φ (q (MvPolynomial.X i)) = emit K (fun n => X (r n) i) := by
    change φ (algebraMap A L (Ideal.Quotient.mk (equations (X ∘ r)) (MvPolynomial.X i))) = _
    rw [hφ]
    change emit K (fun n => MvPolynomial.eval (X (r n)) (MvPolynomial.X i)) = _
    simp only [MvPolynomial.eval_X]
  refine ⟨r,hr,L,inferInstance,φ,GenericDominance.dominated f P ρ φ hc z (m ∘ r)
    (fun j => q (MvPolynomial.X (.inl j))) (fun j => hq (.inl j)) h hu,
    fun i => ⟨_,hq (.inr i)⟩,algebraic _ ?_ φ hφ,
    inferInstance,parameter_heights (X ∘ r) hx' (hm.comp hr) (fun i => (hX i).restrict hr) φ hφ,
    ρ,(fun j => q (MvPolynomial.X (.inl j))),hc,(fun j => hq (.inl j)),hu⟩
  rintro (i|i)
  · exact ⟨_,fun n => LocalProjection.rationalShift_eq f P.kernel P.rational z (m (r n)) i⟩
  · exact ⟨fun n => x (r n) i,fun _ => rfl⟩

end RPH.GenericAlgebraic

