module

public import RPHInputs.Applications
public import RPHInputs.Purity
public import RPHInputs.Factorial
public import OAI.NumberTheory.Vojta.Main
public import RPHInputs.CComparison

@[expose] public section


/-! The entries below supply the five proofs to the original declarations.
The original parameterized declarations are available through `import RPH`. -/
namespace RPH.Final
open RPH.Covers
open scoped Classical

theorem proofP : RPH.Series.BranchPurity := @RPH.Series.branchPurity

theorem proofC : RPH.Splitting.Comparison := @RPH.Splitting.comparison

theorem proofS : OAI.NumberTheory.Vojta.Setup := @OAI.NumberTheory.Vojta.geometric_and_arithmetic_setup

theorem proofV : RPH.VojtaUse.Truncated := @OAI.NumberTheory.Vojta.truncated_height_inequality

theorem proofF : RPH.LogForm.RegularFactorial := @RPH.LogForm.regularFactorial

theorem entryI
    {X : ℝ} {k : ℕ} (hX : 1 < X) (ha : IsAlgebraic ℚ X) (hk : 0 < k)
    (D : Fin k → ℕ) (hD : ∀ i, 0 < D i) (hi : Function.Injective D)
    (u : ℕ → Fin k → ℤ) (hu : BoundedRounding (powerTuple X D) u) :
    (Main.below X k ↔ UH ℚ u) ∧ (UH ℚ u ↔ AllUH u) ∧ (AllUH u ↔ Uniform (powerTuple X D)) :=
  Main.sparse_threshold proofP proofC proofS proofV proofF hX ha hk D hD hi u hu

theorem entryII
    {k : ℕ} {K : Type} [Field K] [NumberField K] {a : ℕ → Fin k → ℝ}
    (f : LocalFrame a K) {z : ℕ → Fin k → ℤ} (hz : BoundedRoundingAt a z) :
    (f.Good ↔ UH ℚ z) ∧ (UH ℚ z ↔ AllUH z) ∧ (AllUH z ↔ UniformAt a) :=
  Main.local_tuple proofP proofC proofS proofV proofF f hz

theorem entryIII
    {J k : ℕ} {X : ℝ} {A : Fin J → Fin k → ℝ}
    (hX : 1 < X) (ha : IsAlgebraic ℚ X) (hA : ∀ j i, IsAlgebraic ℚ (A j i)) :
    ∀ z : ℕ → Fin k → ℤ, BoundedRoundingAt (Coeff.center X A) z →
      (Coeff.good X A ↔ UH ℚ z) ∧ (UH ℚ z ↔ AllUH z) ∧ (AllUH z ↔ UniformAt (Coeff.center X A)) :=
  Coeff.criterion proofP proofC proofS proofV proofF hX ha hA

open RPH.SimplePrime RPH.Coeff

theorem entryIV
    {k J d : ℕ} {X : ℝ} {A : Fin J → Fin k → ℝ}
    {K : Type} [Field K] [NumberField K]
    (w : ℕ → Fin k → ℝ) (hw : BoundedDiff w (Coeff.center X A))
    (z : ∀ m, admissibleTime X A m → Fin k → ℤ)
    (he : Sublinear id (fun m => if h : admissibleTime X A m then
      logErrorAt w m (z m h) else 0))
    (G : ∀ m, admissibleTime X A m → MvPolynomial (Fin k) ℤ)
    (hd : ∀ m h, (G m h).totalDegree ≤ d)
    (hg : ∀ m h, Squarefree (MvPolynomial.map (algebraMap ℤ (AlgebraicClosure ℚ)) (G m h)))
    (hx : Sublinear id (fun m => if h : admissibleTime X A m then coefficientLog (G m h) else 0))
    (D : Coeff.Data X A K) (i : Coeff.independent A) :
    let b m := if h : admissibleTime X A m then MvPolynomial.eval (z m h) (G m h) else (1 : ℤ)
    (∀ T : Finset ℕ, Weighted.Admissible D.frame (SimplePrime.above K T) →
      Coeff.agrees b (untruncated T) ∧ Sublinear id (fun m => repeated T (b m))) ∧
    (∀ c < D.frame.M, D.frame.W c = ⊤ →
      (∀ n, admissibleTime X A (D.frame.M*n+c)) ∧
      Coeff.agrees (fun n => b (D.frame.M*n+c)) (fun a => Real.log |(a : ℝ)|)) ∧
    (Disc.InfiniteThreshold X → (∀ m, admissibleTime X A m) ∧
      Coeff.agrees b (fun a => Real.log |(a : ℝ)|)) :=
  Coeff.Data.simple_primes_on_good_of_boundedDiff proofS proofV proofF w hw z he G hd hg hx D i

/-- The coefficient data for Theorem IV can be chosen from the given algebraic numbers. -/
theorem entryIV_exists
    {k J d : ℕ} {X : ℝ} {A : Fin J → Fin k → ℝ}
    (hX : 1 < X) (ha : IsAlgebraic ℚ X) (hA : ∀ j i, IsAlgebraic ℚ (A j i))
    (w : ℕ → Fin k → ℝ) (hw : BoundedDiff w (Coeff.center X A))
    (z : ∀ m, admissibleTime X A m → Fin k → ℤ)
    (he : Sublinear id (fun m => if h : admissibleTime X A m then
      logErrorAt w m (z m h) else 0))
    (G : ∀ m, admissibleTime X A m → MvPolynomial (Fin k) ℤ)
    (hd : ∀ m h, (G m h).totalDegree ≤ d)
    (hg : ∀ m h, Squarefree (MvPolynomial.map (algebraMap ℤ (AlgebraicClosure ℚ)) (G m h)))
    (hx : Sublinear id (fun m => if h : admissibleTime X A m then coefficientLog (G m h) else 0))
    (i : Coeff.independent A) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (D : Coeff.Data X A K),
    let b m := if h : admissibleTime X A m then MvPolynomial.eval (z m h) (G m h) else (1 : ℤ)
    (∀ T : Finset ℕ, Weighted.Admissible D.frame (SimplePrime.above K T) →
      Coeff.agrees b (untruncated T) ∧ Sublinear id (fun m => repeated T (b m))) ∧
    (∀ c < D.frame.M, D.frame.W c = ⊤ →
      (∀ n, admissibleTime X A (D.frame.M*n+c)) ∧
      Coeff.agrees (fun n => b (D.frame.M*n+c)) (fun a => Real.log |(a : ℝ)|)) ∧
    (Disc.InfiniteThreshold X → (∀ m, admissibleTime X A m) ∧
      Coeff.agrees b (fun a => Real.log |(a : ℝ)|)) := by
  obtain ⟨K,_,_,⟨D⟩⟩ := Coeff.exists_data hX ha hA
  exact ⟨K,inferInstance,inferInstance,D,
    Coeff.Data.simple_primes_on_good_of_boundedDiff proofS proofV proofF w hw z he G hd hg hx D i⟩

/-- The bounded change of center in Theorem III uses the same sequence of integers. -/
theorem entryIII_shift
    {J k : ℕ} {X : ℝ} {A : Fin J → Fin k → ℝ}
    (hX : 1 < X) (ha : IsAlgebraic ℚ X) (hA : ∀ j i, IsAlgebraic ℚ (A j i))
    {w : ℕ → Fin k → ℝ} (hw : BoundedDiff w (Coeff.center X A))
    (z : ℕ → Fin k → ℤ) (hz : BoundedRoundingAt w z) :
    (Coeff.good X A ↔ UH ℚ z) ∧ (UH ℚ z ↔ AllUH z) ∧ (AllUH z ↔ UniformAt w) := by
  obtain ⟨h₁,h₂,h₃⟩ := Coeff.criterion proofP proofC proofS proofV proofF hX ha hA z
    (hw.boundedRoundingAt_iff.mp hz)
  exact ⟨h₁,h₂,h₃.trans hw.uniformAt_iff.symm⟩

/-- The residue tests, uniformity, bounded windows and visit density in one statement. -/
theorem entryII_seed
    {k M : ℕ} {K : Type} [Field K] [NumberField K]
    {a : ℕ → Fin k → ℝ} {b : Fin M → ℕ → Fin k → ℝ}
    (A : ∀ c, LaurentSeed (b c) K) (hM : 0 < M)
    (ha : ∀ c : Fin M, BoundedDiff (fun n => a (M*n+c.val)) (b c)) :
    let P := fun c => (A c).input
    (∀ c : Fin M, (P c).frame.GoodAt 0 ↔ UniformOn a {m | m % M = c.val}) ∧
    UniformOn a {m | LocalInput.passes P hM m} ∧
    (∀ C : ℝ, ∃ T, GeometricThin ℚ T ∧ ∀ m, ¬ LocalInput.passes P hM m →
      ∀ x, Visits.window a m C x → coords ℚ x ∈ T) ∧
    ∀ z, BoundedRoundingAt a z →
      ((∀ c, (P c).frame.GoodAt 0) ↔ UH ℚ z) ∧
      (UH ℚ z ↔ AllUH z) ∧ (AllUH z ↔ UniformAt a) ∧
        Visits.Maximum z (Visits.rate M (LocalInput.passes P hM)) :=
  Main.laurent_result proofP proofC proofS proofV proofF (fun c => (A c).input) hM
    (fun c => by rw [(A c).input_center]; exact ha c)

open RPH.Moving RPH.Projection RPH.Laurent RPH.Parameters RPH.Series RPH.GenericGerms
open RPH.GenericLaurent RPH.GenericIndependence NumberField Filter

/-- Proposition 10.2, including the original set of finite places. -/
theorem twin
    {k : ℕ} {a : ℕ → Fin k → ℝ} {K : Type} [Field K] [NumberField K]
    (f : LocalFrame a K) (c : ℕ) (hc : c < f.M) (p l : ℕ) (P : Split (f.W c) p l)
    (z : ℕ → Fin k → ℤ) (m : ℕ → ℕ) (hm : StrictMono m)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))))
    (E : Type) [Field E] (ρ : K →+* E) (φ : E →+* Sequences K)
    (hρ : FiniteParameters ρ) (hφ : ∀ x, φ (ρ x) = emit K (fun _ => x))
    (hs : SmallMap m φ) (G : RingOf E f.s l) (hg : G ≠ 0) (hq : Squarefree G)
    (b : ℕ → ℤ) (hb : emit K (fun n => (b n : K)) = observe f φ P z m G)
    (T : Finset (FinitePlace K)) :
    ∃ S : Finset (FinitePlace K), T ⊆ S ∧ Weighted.Admissible f S ∧
    (∀ᶠ n in atTop, b n ≠ 0) ∧ ∃ u, Sublinear m u ∧ ∀ᶠ n in atTop,
      ModelHeight.away S (fun v => -Real.log (v (b n : K))) / (Module.finrank ℚ K : ℝ) ≤
        lograd (b n) + u n := by
  let _ : Countable E := countable_parameters hρ
  exact prime_bound f proofS proofV proofF c hc p l P z m hm he E ρ φ hρ hφ hs G hg hq b hb T

open RPH.Groups RPH.Joint RPH.Applications Polynomial

/-- Corollary 6.2, starting from the evaluation morphism of Section 5. -/
theorem split_cover
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {K E : Type} [Field K] [NumberField K] [Field E]
    (f : LocalFrame a K) (P : Split (f.W c) p l) (hc : c < f.M)
    (z : ℕ → Fin k → ℤ) (m : ℕ → ℕ) (hm : StrictMono m)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))))
    (ρ : K →+* E) (φ : E →+* Sequences K)
    (hg : FiniteParameters ρ) (hφ : ∀ x, φ (ρ x) = emit K (fun _ => x)) (hs : SmallMap m φ)
    (Ω : Type) [Field Ω] [Algebra (RingOf E f.s l) Ω] [Algebra (TorusField E f.s l) Ω]
    [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω] [FiniteDimensional (TorusField E f.s l) Ω]
    (τ : Ω →+* Sequences K) (hτ : ∀ x, τ (algebraMap (RingOf E f.s l) Ω x) = observe f φ P z m x) :
    ∃ n : ℕ, 0 < n ∧ ∃ ι : Type, Finite ι ∧ Splitting.Trivial (integralClosure (RingOf E f.s l) Ω)
      (Splitting.power f.s l (algebraMap E (AlgebraicClosure E)) n) ι := by
  let _ : Countable E := countable_parameters hg
  let _ : CharZero E := charZero_of_injective_ringHom ρ.injective
  obtain ⟨hf,het⟩ := Main.etale f P proofP proofS proofV proofF hc z m hm he ρ φ hg hφ hs Ω τ hτ
  exact Splitting.closure_trivial (s := f.s) (l := l) (E := E) proofC _

/-- The second assertion of Proposition 8.1 uses the real threshold. -/
theorem infinite_power
    {k : ℕ} {X : ℝ} (D : Fin k → ℕ) (hx : 1 < X) (ha : IsAlgebraic ℚ X)
    (hD : ∀ i, 0 < D i) (hi : Function.Injective D) (hn : Disc.InfiniteThreshold X) :
    Uniform (powerTuple X D) ∧ ∀ u, BoundedRounding (powerTuple X D) u → AllUH u := by
  obtain ⟨K,_,_,f,y,he,_,H⟩ := Main.power_tuple proofP proofC proofS proofV proofF D hx ha hD hi one_pos
  let _ := f.galois
  apply H
  rintro ⟨n,hpos,hint,hs⟩
  apply hn n hpos
  obtain ⟨hP,hS⟩ := Main.types (Edge.lift_pow he n) (one_lt_pow₀ hx hpos.ne')
  by_cases h : Edge.Circle f.incl (y^n)
  · exact Or.inr (hS.mpr ⟨hint,hs,h⟩)
  · exact Or.inl (hP.mpr ⟨hint,hs,h⟩)

/-- The three density cases of Theorem III, including bounded shifts. -/
theorem entryIII_cases
    {J k : ℕ} {X : ℝ} {A : Fin J → Fin k → ℝ}
    (hX : 1 < X) (ha : IsAlgebraic ℚ X) (hA : ∀ j i, IsAlgebraic ℚ (A j i))
    {w : ℕ → Fin k → ℝ} (hw : BoundedDiff w (Coeff.center X A))
    (z : ℕ → Fin k → ℤ) (hz : BoundedRoundingAt w z) :
    (¬ Coeff.independent A → Visits.Maximum z 1 ∧
      ∀ C, ∃ T, GeometricThin ℚ T ∧ ∀ m x, Visits.window w m C x → coords ℚ x ∈ T) ∧
    (Coeff.independent A → (∀ h, ¬ Coeff.First X h) → UniformAt w ∧ Visits.Maximum z 0) ∧
    (Coeff.independent A → ∀ h, Coeff.First X h →
      UniformOn w {m | Coeff.passes X A h (m%h)} ∧
      Visits.Maximum z (Visits.rate h (Coeff.passes X A h)) ∧
      ∀ C, ∃ T, GeometricThin ℚ T ∧ ∀ m, ¬ Coeff.passes X A h (m%h) →
        ∀ x, Visits.window w m C x → coords ℚ x ∈ T) := by
  have hz' := hw.boundedRoundingAt_iff.mp hz
  refine ⟨fun hd => ⟨(Coeff.dependent hX ha hA hd hz').2, Coeff.dependent_window hX ha hA hd hw⟩,?_,?_⟩
  · intro hi hn
    have hg : Coeff.good X A := ⟨hi, fun h hh => (hn h hh).elim⟩
    obtain ⟨h₁,h₂,h₃⟩ := Coeff.criterion proofP proofC proofS proofV proofF hX ha hA z hz'
    exact ⟨hw.uniformAt_iff.mpr (h₃.mp (h₂.mp (h₁.mp hg))),
      Coeff.no_exceptional proofP proofC proofS proofV proofF hX ha hA hi hn hz'⟩
  · intro hi h hm
    have hu := Coeff.uniform_passes proofP proofC proofS proofV proofF hX ha hA hm hw
    refine ⟨hu.of_subset (fun _ hg => ⟨hi,hg⟩),
      Coeff.frequency proofP proofC proofS proofV proofF hX ha hA hi hm hz',?_⟩
    intro C
    obtain ⟨T,ht,hT⟩ := Coeff.capture_width hX ha hA hm hw C
    exact ⟨T,ht,fun m hm => hT m (fun H => hm H.2)⟩

/-- Corollary 9.1 in the real formulation of the threshold. -/
theorem groups {x : ℝ} {k : ℕ} (hx : 1 < x) (ha : IsAlgebraic ℚ x)
    (hk : 2 ≤ k) (hb : Main.below x k) :
    ∀ᶠ m : ℕ in atTop,
      Direct (fun i : Set.Icc 2 k => i.val)
        (fun i => rationalFamily (rounded x (splitCoeff i.val) m)) ∧
      ((∏ i : Set.Icc 2 k, rationalFamily (rounded x (splitCoeff i.val) m)).map
        (algebraMap ℚ ℝ)).Splits ∧
      ∃ r : (Σ i : Set.Icc 2 k, Fin i.val) → ℝ, Function.Injective r ∧
        ∀ i a, aeval (r ⟨i,a⟩) (rationalFamily (rounded x (splitCoeff i.val) m)) = 0 := by
  obtain ⟨K,_,_,g,t,he,_,H⟩ := Main.from_threshold proofP proofC proofS proofV proofF hx ha hk
  let _ := g.galois
  exact (H ((Main.threshold_iff he hx k).mp hb)).2

/-- Corollary 9.2 in the real formulation of the threshold. -/
theorem gaps {x : ℝ} (hx : 1 < x) (ha : IsAlgebraic ℚ x) (hb : Main.below x 2) :
    (∀ᶠ m : ℕ in atTop, ∀ y : ℤ, ∀ n : ℕ, 2 ≤ n → gap x m ≠ y^n) ∧
    (∀ᶠ m : ℕ in atTop, ∀ j : ℕ, gap x m ≠ (Nat.fib j:ℤ)) ∧
    ∀ P : Polynomial ℚ, 2 ≤ P.natDegree → ∀ᶠ m : ℕ in atTop, ∀ y : ℚ, (gap x m : ℚ) ≠ P.eval y := by
  obtain ⟨K,_,_,g,t,he,_,H⟩ := Main.gap_threshold proofP proofC proofS proofV proofF hx ha
  let _ := g.galois
  exact H ((Main.threshold_iff he hx 2).mp hb)

end RPH.Final
