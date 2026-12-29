import RPH.FactorAdditive
import RPH.FactorNonzero
import RPH.FixedSpecialization

/-! Combining generic nonvanishing, the product over embeddings,
the volume bound for a small basis and the local factor estimates. -/
noncomputable section
namespace RPH.Factor
open Series
variable {k : ℕ} {a : Fin k → ℝ} {K : Type} [Field K] [NumberField K]

theorem nonzero (f : Frame a K) (hg : f.Good) : MovingNonzero a :=
  moving_nonzero (rational_nonzero (captures f (Specialization.fixed K) hg))

theorem uniform_of_irreducible (f : Frame a K) (hg : f.Good) (h : IrreducibleRoots a) :
    Uniform a :=
  Symmetric.uniform (nonzero f hg) (root_exclusion h) (Ordering.ordering_comparison k)

theorem uniform (f : Frame a K) (hg : f.Good) (hp : Purity f.s)
    (hb : PoleBound f) (hs : EtaleSplits f.s) : Uniform a :=
  uniform_of_irreducible f hg (irreducible_roots f (Specialization.fixed K) hg
    (RegularConstants.regular_after_power f) (lift f (Specialization.fixed K) hp hb) hs)

end RPH.Factor
