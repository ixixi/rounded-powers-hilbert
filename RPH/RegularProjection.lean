module

public import RPH.LocalRegularity
public import RPH.RegularConstants
public import RPH.GenericFields

@[expose] public section


/-! The projected part of every power substitution remains regular over
each countable field extending the specified number field. -/
noncomputable section
open IntermediateField RPH.Constants RPH.Projection
namespace RPH.RegularConstants
variable {k p l c : ℕ} {a : ℕ → Fin k → ℝ}
  {K B : Type} [Field K] [NumberField K] [Field B] [Countable B] [CharZero B]

theorem projected (f : LocalFrame a K) (h : f.GoodAt c) (P : Split (f.W c) p l)
    (ι : K →+* B) {N : ℕ} (hN : 0 < N) :
    let Y := Image.overFieldAt f P.π c N ι
    AlgebraicIndependent B Y ∧
    ∀ x : Functions f.s B, IsAlgebraic (adjoin B (Set.range Y)) x → x ∈ adjoin B (Set.range Y) := by
  let _ : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  obtain ⟨σ,hσ⟩ := GenericFields.extend ι f.incl.toRingHom
  apply regular σ
  have he : (fun i => changeField f.s σ (Image.overFieldAt f P.π c N ι i)) =
      f.pullback P.π c N := by
    funext i
    simp only [Image.overFieldAt, Image.coordinatesAt, Image.laurent_generic, LocalFrame.pullback,
      map_sum, map_mul, map_prod, change_scalar, map_zpow₀, map_pow,hσ]
    change (∑ u ∈ f.support, algebraMap ℂ _ (f.incl (f.projected P.π c u i)) *
      ∏ j, (changeField f.s σ (pol (MvPolynomial.X j)) ^ N) ^ u j) = _
    simp only [change_pol, MvPolynomial.map_X]
  rw [he]
  exact h _ _ P.onto P.rational P.kernel _ hN

end RPH.RegularConstants
