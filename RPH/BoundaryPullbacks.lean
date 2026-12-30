module

public import RPH.LocalFinite
public import RPH.BoundaryDegree

@[expose] public section


/-! The degree obstruction on any residue class and for any projection.
The dimension inequality is only needed for the first pullback. -/
noncomputable section
open IntermediateField RPH.Coordinate
namespace RPH.GeometricField
variable {k d n : ℕ} {K : Type} [Field K] [NumberField K] {a : ℕ → Fin k → ℝ}
    (f : LocalFrame a K) (π : (Fin k → K) →ₗ[K] (Fin d → K)) (c : ℕ)

theorem pullback_degree (hs : f.s ≤ d)
    (hi : AlgebraicIndependent ℂ (f.pullback π c 1)) (hn : 0 < n) :
    let T := adjoin ℂ (Set.range (f.pullback π c n))
    AlgebraicIndependent ℂ (f.pullback π c n) ∧ FiniteDimensional T (F f.s) ∧
      n ^ f.s ∣ Module.finrank T (F f.s) ∧ n ^ f.s ≤ Module.finrank T (F f.s) := by
  have h := power_degree (f.pullback π c 1) 0 hn hs
  dsimp only at h
  have he : (fun i => algebraMap ℂ (F f.s) ((0 : Fin d → ℂ) i) + upward hn (f.pullback π c 1 i))
      = upward hn ∘ f.pullback π c 1 := by
    funext i
    rw [Pi.zero_apply,map_zero,zero_add]
    rfl
  rw [he] at h
  rw [pullbacksAt f π c hn]
  have hi' := hi.map' (f := upward hn) (upward hn).injective
  exact ⟨hi', h hi'⟩

theorem square_obstruction (hp : 0 < f.s) (hs : f.s ≤ d) :
    ¬ Geometric (f.pullback π c) := by
  intro hg
  obtain ⟨_,hf,_,hle⟩ := pullback_degree f π c hs (hg 1 le_rfl).1 (by decide : 0 < 2)
  let T := adjoin ℂ (Set.range (f.pullback π c 2))
  have ht : T = ⊤ := by
    refine top_unique fun z _ => (hg 2 (by decide)).2 z ?_
    exact Algebra.IsAlgebraic.isAlgebraic z
  change 2 ^ f.s ≤ Module.finrank T (F f.s) at hle
  rw [ht, IntermediateField.finrank_top] at hle
  exact (not_lt_of_ge hle) (one_lt_pow₀ (by decide) hp.ne')

end RPH.GeometricField
