module

public import RPH.AppliedCriteria
public import RPH.ModelHeightComparison
public import RPH.ModelHeightDivisorApply
public import RPH.PowerFamily
public import RPH.EdgeCharts
public import RPH.RadicalExamples

@[expose] public section


/-! Main statements. All five inputs are independent of the number field,
the tuple, the auxiliary frame and the chosen rounding. -/
noncomputable section
open Filter Polynomial RPH.Series RPH.Covers RPH.Projection RPH.GeometricField
open RPH.Groups RPH.Joint RPH.Applications RPH.ModelHeight RPH.VojtaUse
namespace RPH.Main

variable (hp : BranchPurity) (hc : Splitting.Comparison)
  (hs : OAI.NumberTheory.Vojta.Setup) (hv : Truncated) (hr : LogForm.RegularFactorial)
include hp hc hs hv hr
variable {k : ℕ} {K : Type} [Field K] [NumberField K] {a : Fin k → ℝ}
  (f : Frame a K) {z : ℕ → Fin k → ℤ}

theorem uniform (hg : f.Good) : Uniform a :=
  Criteria.uniform hp hc f hg (pole_bound_of_divisors f.localFrame hs hv hp hr)

theorem tuple (hz : BoundedRounding a z) :
    (f.Good ↔ UH ℚ z) ∧ (UH ℚ z ↔ AllUH z) ∧ (AllUH z ↔ Uniform a) :=
  Criteria.tuple hp hc f (pole_bound_of_divisors f.localFrame hs hv hp hr) hz

theorem independent {E : Type} [Field E] [NumberField E] (g : Frame a E) : f.Good ↔ g.Good :=
  (tuple hp hc hs hv hr f (boundedRounding_floor a)).1.trans
    (tuple hp hc hs hv hr g (boundedRounding_floor a)).1.symm

theorem finite_tuple :
    ∃ (D L : Fin f.M → ℕ)
      (P : ∀ c : Fin f.M, Split (f.W c) (D c) (L c)) (S : Fin f.M → Finset ℕ),
      (∀ c, D c + L c = k ∧ Module.finrank K (f.W c) = L c ∧ ∀ p ∈ S c, p.Prime) ∧
      (f.Good ↔ ∀ c, checkClass (f.pullback (P c).π c 1) (S c)) ∧
      (∀ u, BoundedRounding a u →
          ((∀ c, checkClass (f.pullback (P c).π c 1) (S c)) ↔ UH ℚ u) ∧
          (UH ℚ u ↔ AllUH u) ∧ (AllUH u ↔ Uniform a)) := by
  obtain ⟨D,L,P,S,h,hg,H⟩ := Criteria.finite_tuple hp hc f
  exact ⟨D,L,P,S,h,hg,
    H (pole_bound_of_divisors _ hs hv hp hr)⟩

theorem threshold {X : ℝ} (hX : 1 < X) (ha : IsAlgebraic ℚ X) (hk : 0 < k) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (g : Frame (consecutive X k) L)
      (x : L), g.incl x = X ∧
      (0 < Rank.collapse g.incl x → 2 * Rank.collapse g.incl x ∣ g.M) ∧
      (∀ u, BoundedRounding (consecutive X k) u →
          (BelowThreshold g.incl x k ↔ UH ℚ u) ∧
          (UH ℚ u ↔ AllUH u) ∧ (AllUH u ↔ Uniform (consecutive X k))) := by
  obtain ⟨L,_,_,g,x,he,hd,H⟩ := Criteria.threshold hp hc hX ha hk
  exact ⟨L,inferInstance,inferInstance,g,x,he,hd,
    H (pole_bound_of_divisors _ hs hv hp hr)⟩

theorem from_threshold {x : ℝ} {k : ℕ} (hx : 1 < x) (ha : IsAlgebraic ℚ x) (hk : 2 ≤ k) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (g : Frame (consecutive x k) L)
      (t : L), g.incl t = x ∧
      (0 < Rank.collapse g.incl t → 2 * Rank.collapse g.incl t ∣ g.M) ∧
      (BelowThreshold g.incl t k →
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
    fun hT => H hT (pole_bound_of_divisors _ hs hv hp hr)⟩

theorem gap_threshold {x : ℝ} (hx : 1 < x) (ha : IsAlgebraic ℚ x) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (g : Frame (consecutive x 2) L)
      (t : L), g.incl t = x ∧
      (0 < Rank.collapse g.incl t → 2 * Rank.collapse g.incl t ∣ g.M) ∧
      (BelowThreshold g.incl t 2 →
       (∀ᶠ m : ℕ in atTop, ∀ y : ℤ, ∀ n : ℕ, 2 ≤ n → gap x m ≠ y^n) ∧
       (∀ᶠ m : ℕ in atTop, ∀ j : ℕ, gap x m ≠ (Nat.fib j:ℤ)) ∧
       ∀ P : Polynomial ℚ, 2 ≤ P.natDegree → ∀ᶠ m : ℕ in atTop, ∀ y : ℚ, (gap x m : ℚ) ≠ P.eval y) := by
  obtain ⟨L,_,_,g,t,he,hd,H⟩ := Criteria.gap_threshold hp hc hx ha
  exact ⟨L,inferInstance,inferInstance,g,t,he,hd,
    fun hT => H hT (pole_bound_of_divisors _ hs hv hp hr)⟩


theorem matrix {l : ℕ} (ha : ∀ i, 1 < a i) (halg : ∀ i, IsAlgebraic ℚ (a i))
    (hi : Function.Injective a) (hni : ∀ i, ¬ IsIntegral ℤ (a i)) :
      ∀ (A : Matrix (Fin l) (Fin k) ℚ) (w : ℕ → Fin l → ℤ), Linear.RoundedCombination A a w →
        (UH ℚ w ↔ A.rank = l) := by
  obtain ⟨L,_,_,f,H⟩ := Criteria.matrix hp hc ha halg hi hni
  exact H (pole_bound_of_divisors _ hs hv hp hr)

theorem rational {l : ℕ} {x : ℝ} (hx : 1 < x) (ha : IsAlgebraic ℚ x) (hi : ¬ IsIntegral ℤ x)
    (s q : Fin l → Polynomial ℚ) (hq : ∀ i, q i ≠ 0) :
      ∀ z : ℕ → Fin l → ℤ, (∀ m i, aeval (x^m) (q i) ≠ 0 →
        z m i = ⌊aeval (x^m) (s i) / aeval (x^m) (q i)⌋) →
      (UH ℚ z ↔ LinearIndependent ℚ (fun i : Option (Fin l) =>
        i.elim (1 : Polynomial ℚ) (fun j => s j / q j))) := by
  obtain ⟨d,L,_,_,f,H⟩ := Criteria.rational hp hc hx ha hi s q hq
  exact H (pole_bound_of_divisors _ hs hv hp hr)

theorem full (ha : ∀ i, 1 < a i) (halg : ∀ i, IsAlgebraic ℚ (a i)) (hinj : Function.Injective a)
    (hni : ∀ i, ¬ IsIntegral ℤ (a i)) :
    Uniform a ∧ ∀ u, BoundedRounding a u → AllUH u := by
  obtain ⟨_,_,_,f,_⟩ := Frame.exists_tuple a halg ha (show 0 < 1 from one_pos)
  exact Criteria.full hp hc f (pole_bound_of_divisors _ hs hv hp hr) ha hinj hni

theorem quintics :
    ∀ᶠ m : ℕ in atTop,
      SymmetricGroup (fun i : Fin 5 => ⌊((3:ℝ)/2)^((i.val+1)*m)⌋) ∧
      SymmetricGroup (fun i : Fin 5 => ⌊(splitFive i:ℝ)*((3:ℝ)/2)^((i.val+1)*m)⌋) :=
  Groups.quintics (uniform hp hc hs hv hr _ RationalFrame.good)

open RPH.Radical in
theorem transition :
    ∀ᶠ m : ℕ in atTop,
      let q := ((3:ℚ)/2)^m
      let p := geometric 5 q
      let v := fun i : Fin 5 => ⌊(q:ℝ)^(i.val+1)⌋
      let w := fun i : Fin 5 => ⌊(splitFive i:ℝ)*(q:ℝ)^(i.val+1)⌋
      IsSplittingField ℚ (IntermediateField.adjoin ℚ {sqrtMinusThree}) p ∧
      Module.finrank ℚ p.SplittingField = 2 ∧ Nonempty (p.Gal ≃* Multiplicative (ZMod 2)) ∧
      (∀ z : ℂ, aeval z p = 0 → z ∈ solvableByRad ℚ ℂ) ∧
      (∀ i : Fin 5, |(v i:ℝ) - (q:ℝ)^(i.val+1)| / (q:ℝ)^(i.val+1) <
        ((2:ℝ)/3)^((i.val+1)*m)) ∧
      Quintic (rationalFamily v) ∧ Quintic (rationalFamily w) ∧ DistinctRealRoots w :=
  Radical.transition (uniform hp hc hs hv hr _ RationalFrame.good)

theorem power_tuple {X : ℝ} (D : Fin k → ℕ)
    (hX : 1 < X) (ha : IsAlgebraic ℚ X) (hD : ∀ i, 0 < D i)
    (hi : Function.Injective D) {n : ℕ} (hn : 0 < n) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (f : Frame (powerTuple X D) L)
      (x : L), f.incl x = X ∧ n ∣ f.M ∧
      ((¬ ∃ m, Exceptional f.incl x m) →
       Uniform (powerTuple X D) ∧ ∀ u, BoundedRounding (powerTuple X D) u → AllUH u) := by
  obtain ⟨L,_,_,g,x,hx,hm,h⟩ := LogCriteria.power_tuple D hp hc hs hv hX ha hD hi hn
  exact ⟨L,inferInstance,inferInstance,g,x,hx,hm,
    fun he => h he (branch_log_sections g.localFrame hs hp hr)⟩

theorem tuple_exists (ha : ∀ i, IsAlgebraic ℚ (a i)) (h : ∀ i, 1 < a i)
    {n : ℕ} (hn : 0 < n) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (g : Frame a L), n ∣ g.M ∧
      ∀ u, BoundedRounding a u →
        (g.Good ↔ UH ℚ u) ∧ (UH ℚ u ↔ AllUH u) ∧ (AllUH u ↔ Uniform a) := by
  obtain ⟨L,_,_,g,hm⟩ := Frame.exists_tuple a ha h hn
  exact ⟨L,inferInstance,inferInstance,g,hm,fun _ hz => tuple hp hc hs hv hr g hz⟩

open RPH.Edge

def Positive (x : ℝ) (k : ℕ) : Prop :=
  Uniform (consecutive x k) ∧ ∀ u, BoundedRounding (consecutive x k) u → AllUH u

theorem positive {a : ℝ} {k : ℕ} (ha : Success a k) : Positive a k := by
  obtain ⟨L,_,_,g,_,H⟩ := ha
  exact H (Specialization.fixed L) (purity_of_branch hp _) (pole_bound_of_divisors g.localFrame hs hv hp hr)
    (Splitting.etale_splits hc)

theorem one_criterion {a : ℝ} (ha : 1 < a) (halg : IsAlgebraic ℚ a) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (f : Frame (consecutive a 1) L),
      (f.Good ↔ ¬Obstruction a) ∧
      (∀ u, BoundedRounding (consecutive a 1) u →
          (¬UH ℚ u ↔ Obstruction a) ∧ (UH ℚ u ↔ Uniform (consecutive a 1)) ∧
          (UH ℚ u ↔ AllUH u)) := by
  obtain ⟨L,_,_,f,hg,H⟩ := Edge.one_criterion ha halg
  exact ⟨L,inferInstance,inferInstance,f,hg,H (Specialization.fixed L)
    (purity_of_branch hp _) (pole_bound_of_divisors f.localFrame hs hv hp hr) (Splitting.etale_splits hc)⟩

theorem examples :
    Failure (Real.sqrt 2) 1 ∧ Failure Real.goldenRatio 1 ∧
    Positive (1+Real.sqrt 3) 1 ∧ Failure (1+Real.sqrt 3) 2 ∧
    Positive largest 1 ∧ Failure largest 2 ∧
    ∀ k, 0 < k → Positive (3/2) k ∧ Positive cubeRoot k := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := quadratic_examples
  exact ⟨h₁,h₂,positive hp hc hs hv hr h₃,h₄,positive hp hc hs hv hr salem_boundary.1,salem_boundary.2,
    fun k hk => ⟨positive hp hc hs hv hr (three_halves.2 k hk),positive hp hc hs hv hr (seven_fifths.2.2.2 k hk)⟩⟩

end RPH.Main
