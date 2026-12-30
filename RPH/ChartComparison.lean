module

public import RPH.AppliedCriteria
public import RPH.ModelHeightFinish

@[expose] public section


/-! The conclusions after constructing compatible local differentials, the counting
model and the comparisons at all places outside a finite set. -/
noncomputable section
open Filter Polynomial RPH.Series RPH.Covers RPH.Projection RPH.GeometricField
open RPH.Groups RPH.Joint RPH.Applications RPH.ModelHeight RPH.VojtaUse
namespace RPH.ModelCriteria

variable (hp : BranchPurity) (hc : Splitting.Comparison)
  (hs : OAI.NumberTheory.Vojta.Setup) (hv : Truncated) (hr : LogForm.RegularFactorial)
include hp hc hs hv hr
variable {k : ℕ} {K : Type} [Field K] [NumberField K] {a : Fin k → ℝ}
  (f : Frame a K) {z : ℕ → Fin k → ℤ}

theorem uniform (hg : f.Good) (hb : LogComparison f.localFrame) : Uniform a :=
  Criteria.uniform hp hc f hg (pole_bound_of_comparison f.localFrame hs hv hp hr hb)

theorem tuple (hb : LogComparison f.localFrame) (hz : BoundedRounding a z) :
    (f.Good ↔ UH ℚ z) ∧ (UH ℚ z ↔ AllUH z) ∧ (AllUH z ↔ Uniform a) :=
  Criteria.tuple hp hc f (pole_bound_of_comparison f.localFrame hs hv hp hr hb) hz

theorem independent {E : Type} [Field E] [NumberField E] (g : Frame a E)
    (hb : LogComparison f.localFrame) (hb' : LogComparison g.localFrame) : f.Good ↔ g.Good :=
  (tuple hp hc hs hv hr f hb (boundedRounding_floor a)).1.trans
    (tuple hp hc hs hv hr g hb' (boundedRounding_floor a)).1.symm

theorem finite_tuple :
    ∃ (D L : Fin f.M → ℕ)
      (P : ∀ c : Fin f.M, Split (f.W c) (D c) (L c)) (S : Fin f.M → Finset ℕ),
      (∀ c, D c + L c = k ∧ Module.finrank K (f.W c) = L c ∧ ∀ p ∈ S c, p.Prime) ∧
      (f.Good ↔ ∀ c, checkClass (f.pullback (P c).π c 1) (S c)) ∧
      (LogComparison f.localFrame →
        ∀ u, BoundedRounding a u →
          ((∀ c, checkClass (f.pullback (P c).π c 1) (S c)) ↔ UH ℚ u) ∧
          (UH ℚ u ↔ AllUH u) ∧ (AllUH u ↔ Uniform a)) := by
  obtain ⟨D,L,P,S,h,hg,H⟩ := Criteria.finite_tuple hp hc f
  exact ⟨D,L,P,S,h,hg,
    fun hb => H (pole_bound_of_comparison _ hs hv hp hr hb)⟩

theorem threshold {X : ℝ} (hX : 1 < X) (ha : IsAlgebraic ℚ X) (hk : 0 < k) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (g : Frame (consecutive X k) L)
      (x : L), g.incl x = X ∧
      (0 < Rank.collapse g.incl x → 2 * Rank.collapse g.incl x ∣ g.M) ∧
      (LogComparison g.localFrame →
        ∀ u, BoundedRounding (consecutive X k) u →
          (BelowThreshold g.incl x k ↔ UH ℚ u) ∧
          (UH ℚ u ↔ AllUH u) ∧ (AllUH u ↔ Uniform (consecutive X k))) := by
  obtain ⟨L,_,_,g,x,he,hd,H⟩ := Criteria.threshold hp hc hX ha hk
  exact ⟨L,inferInstance,inferInstance,g,x,he,hd,
    fun hb => H (pole_bound_of_comparison _ hs hv hp hr hb)⟩

theorem from_threshold {x : ℝ} {k : ℕ} (hx : 1 < x) (ha : IsAlgebraic ℚ x) (hk : 2 ≤ k) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (g : Frame (consecutive x k) L)
      (t : L), g.incl t = x ∧
      (0 < Rank.collapse g.incl t → 2 * Rank.collapse g.incl t ∣ g.M) ∧
      (BelowThreshold g.incl t k → LogComparison g.localFrame →
        Uniform (consecutive x k) ∧
        ∀ᶠ m : ℕ in atTop,
          Direct (fun i : Set.Icc 2 k => i.val)
            (fun i => rationalFamily (rounded x (splitCoeff i.val) m)) ∧
          ((∏ i : Set.Icc 2 k, rationalFamily (rounded x (splitCoeff i.val) m)).map
            (algebraMap ℚ ℝ)).Splits ∧
          ∃ r : (Σ i : Set.Icc 2 k, Fin i.val) → ℝ, Function.Injective r ∧
            ∀ i a, aeval (r ⟨i,a⟩) (rationalFamily (rounded x (splitCoeff i.val) m)) = 0) := by
  obtain ⟨L,_,_,g,t,he,hd,H⟩ := Criteria.from_threshold hp hc hx ha hk
  exact ⟨L,inferInstance,inferInstance,g,t,he,hd,
    fun hT hb => H hT (pole_bound_of_comparison _ hs hv hp hr hb)⟩

theorem gap_threshold {x : ℝ} (hx : 1 < x) (ha : IsAlgebraic ℚ x) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (g : Frame (consecutive x 2) L)
      (t : L), g.incl t = x ∧
      (0 < Rank.collapse g.incl t → 2 * Rank.collapse g.incl t ∣ g.M) ∧
      (BelowThreshold g.incl t 2 → LogComparison g.localFrame →
       (∀ᶠ m : ℕ in atTop, ∀ y : ℤ, ∀ n : ℕ, 2 ≤ n → gap x m ≠ y^n) ∧
       (∀ᶠ m : ℕ in atTop, ∀ j : ℕ, gap x m ≠ (Nat.fib j:ℤ)) ∧
       ∀ P : Polynomial ℚ, 2 ≤ P.natDegree → ∀ᶠ m : ℕ in atTop, ∀ y : ℚ, (gap x m : ℚ) ≠ P.eval y) := by
  obtain ⟨L,_,_,g,t,he,hd,H⟩ := Criteria.gap_threshold hp hc hx ha
  exact ⟨L,inferInstance,inferInstance,g,t,he,hd,
    fun hT hb => H hT (pole_bound_of_comparison _ hs hv hp hr hb)⟩


theorem matrix {l : ℕ} (ha : ∀ i, 1 < a i) (halg : ∀ i, IsAlgebraic ℚ (a i))
    (hi : Function.Injective a) (hni : ∀ i, ¬ IsIntegral ℤ (a i)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (f : Frame a L),
      LogComparison f.localFrame →
      ∀ (A : Matrix (Fin l) (Fin k) ℚ) (w : ℕ → Fin l → ℤ), Linear.RoundedCombination A a w →
        (UH ℚ w ↔ A.rank = l) := by
  obtain ⟨L,_,_,f,H⟩ := Criteria.matrix hp hc ha halg hi hni
  exact ⟨L,inferInstance,inferInstance,f,
    fun hb => H (pole_bound_of_comparison _ hs hv hp hr hb)⟩

theorem rational {l : ℕ} {x : ℝ} (hx : 1 < x) (ha : IsAlgebraic ℚ x) (hi : ¬ IsIntegral ℤ x)
    (s q : Fin l → Polynomial ℚ) (hq : ∀ i, q i ≠ 0) :
    ∃ (d : ℕ) (L : Type) (_ : Field L) (_ : NumberField L) (f : Frame (consecutive x d) L),
      LogComparison f.localFrame →
      ∀ z : ℕ → Fin l → ℤ, (∀ m i, aeval (x^m) (q i) ≠ 0 →
        z m i = ⌊aeval (x^m) (s i) / aeval (x^m) (q i)⌋) →
      (UH ℚ z ↔ LinearIndependent ℚ (fun i : Option (Fin l) =>
        i.elim (1 : Polynomial ℚ) (fun j => s j / q j))) := by
  obtain ⟨d,L,_,_,f,H⟩ := Criteria.rational hp hc hx ha hi s q hq
  exact ⟨d,L,inferInstance,inferInstance,f,
    fun hb => H (pole_bound_of_comparison _ hs hv hp hr hb)⟩

theorem full (hb : LogComparison f.localFrame) (ha : ∀ i, 1 < a i) (hinj : Function.Injective a)
    (hni : ∀ i, ¬ IsIntegral ℤ (a i)) :
    Uniform a ∧ ∀ u, BoundedRounding a u → AllUH u :=
  Criteria.full hp hc f (pole_bound_of_comparison _ hs hv hp hr hb) ha hinj hni

theorem quintics (hb : LogComparison RationalFrame.threeHalves.localFrame) :
    ∀ᶠ m : ℕ in atTop,
      SymmetricGroup (fun i : Fin 5 => ⌊((3:ℝ)/2)^((i.val+1)*m)⌋) ∧
      SymmetricGroup (fun i : Fin 5 => ⌊(splitFive i:ℝ)*((3:ℝ)/2)^((i.val+1)*m)⌋) :=
  Groups.quintics (uniform hp hc hs hv hr _ RationalFrame.good hb)

end RPH.ModelCriteria
