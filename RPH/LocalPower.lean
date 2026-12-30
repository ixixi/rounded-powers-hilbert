module

public import RPH.LocalSmall

@[expose] public section


/-! Ordinary power centres as a special case, with no change to the
character lattice, the quotient, or any of its power pullbacks. -/
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
namespace RPH
variable {k d : ℕ} {K : Type} [Field K] [NumberField K]

namespace Frame
variable {a : Fin k → ℝ} (f : Frame a K)

def localFrame : LocalFrame (fun m i => a i ^ m) K where
  galois := f.galois
  incl := f.incl
  M := f.M
  pos := f.pos
  s := f.s
  g := f.g
  free := f.free
  support := f.support
  seed := fun c x i => if x = f.b i ^ f.M then f.b i ^ c else 0
  covers := by
    intro c x h σ
    have hx : ∃ i, x = f.b i ^ f.M := by
      by_contra! hn
      apply h
      funext i
      simp [hn i]
    obtain ⟨i,rfl⟩ := hx
    exact f.covers σ i
  lift := by
    intro c n i
    have h := congrFun (f.chart_sum (AlgEquiv.refl) c n) i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,chart] at h
    refine (congrArg f.incl h).trans ?_
    change f.incl (f.b i ^ (f.M*n+c)) = (a i ^ (f.M*n+c) : ℝ)
    rw [map_pow,f.lift,Complex.ofReal_pow]

theorem localFrame_coeff (c : ℕ) (v : Place K) (x : K) :
    f.localFrame.coeff c v x = chart f.b f.M c v x := by
  cases v with
  | inl σ =>
    funext i
    simp [LocalFrame.coeff,localFrame,chart,apply_ite σ.symm]
  | inr => rfl

theorem localFrame_W (c : ℕ) : f.localFrame.W c = f.W c := by
  simp only [LocalFrame.W,localFrame_coeff]
  rfl

theorem localFrame_projected (π : (Fin k → K) →ₗ[K] (Fin d → K)) (c : ℕ) :
    f.localFrame.projected π c = f.projected π c := by
  funext u
  unfold LocalFrame.projected projected
  simp only [localFrame_coeff]
  rfl

theorem localFrame_pullback (π : (Fin k → K) →ₗ[K] (Fin d → K)) (c : ℕ) :
    f.localFrame.pullback π c = f.pullback π c := by
  funext N i
  unfold LocalFrame.pullback pullback
  rw [localFrame_projected]
  rfl

theorem localFrame_goodAt (c : ℕ) : f.localFrame.GoodAt c ↔ f.GoodAt c := by
  simp only [LocalFrame.GoodAt,localFrame_W,localFrame_pullback]
  rfl

theorem localFrame_good : f.localFrame.Good ↔ f.Good := by
  simp only [LocalFrame.Good,localFrame_goodAt]
  rfl

theorem localFrame_shift (π : (Fin k → K) →ₗ[K] (Fin d → K)) (c : ℕ)
    (z : ℕ → Fin k → ℤ) :
    f.localFrame.shift π c z = f.shift π c z := by
  funext n
  unfold LocalFrame.shift shift LocalFrame.projectedValue projectedValue
  rw [localFrame_projected]
  rfl

end Frame
end RPH
