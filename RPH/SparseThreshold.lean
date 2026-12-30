module

public import RPH.SparseReduction
public import RPH.Sparse

@[expose] public section


/-! Exact threshold for arbitrary distinct positive integer exponents. -/
noncomputable section
open RPH.Covers RPH.Series RPH.VojtaUse
namespace RPH.Sparse

theorem pairRegular : PairRegular := fun E he hi hd A ha B => pair E he hi hd A ha B

theorem productRegular : ProductRegular :=
  fun E he hi hd A ha C hc => product E he hi hd A ha C hc

theorem goodAt {k h : ℕ} {K : Type} [Field K] [NumberField K]
    {X : ℝ} {D : Fin k → ℕ} (f : Frame (powerTuple X D) K)
    (hX : 1 < X) (hk : 0 < k) (hD : ∀ i, 0 < D i)
    (hi : Function.Injective D) {x : K} (he : f.incl x = X)
    (hint : IsIntegral ℤ x) (hh : h = Rank.collapse f.incl x)
    (hM : h ∣ f.M) (c : ℕ) :
    f.GoodAt c ↔ Fintype.card (survivingRows D h c) < conjugateRank f.incl (x^h) :=
  goodAt_iff pairRegular productRegular f hX hk hD hi he hint hh hM c

end RPH.Sparse

namespace RPH.Main
theorem sparse_threshold
    (hp : BranchPurity) (hc : Splitting.Comparison)
    (hs : OAI.NumberTheory.Vojta.Setup) (hv : Truncated) (hr : LogForm.RegularFactorial)
    {X : ℝ} {k : ℕ} (hX : 1 < X) (ha : IsAlgebraic ℚ X) (hk : 0 < k)
    (D : Fin k → ℕ) (hD : ∀ i, 0 < D i) (hi : Function.Injective D)
    (u : ℕ → Fin k → ℤ) (hu : BoundedRounding (powerTuple X D) u) :
    (below X k ↔ UH ℚ u) ∧ (UH ℚ u ↔ AllUH u) ∧ (AllUH u ↔ Uniform (powerTuple X D)) :=
  Sparse.reduction Sparse.pairRegular Sparse.productRegular hp hc hs hv hr hX ha hk D hD hi u hu

end RPH.Main
