module

public import RPH.RootSeries
public import RPH.RootSpecialization
public import RPH.RationalGerms
public import RPH.RootResidue

@[expose] public section


/-! The algebraic end of the rational obstruction. The inputs remaining
for the positive direction are genericity and geometric splitting. -/
noncomputable section
open Filter Polynomial Height RPH.Parameters RPH.GenericGerms RPH.Bounds RPH.Constants
open scoped Classical
namespace RPH.Series
variable {k D : ℕ} {K E C L A : Type} [Field K] [Field E] [Field C] [Field L] [Field A]

theorem char_zero (φ : E →+* Sequences ℚ) : CharZero E := by
  constructor
  intro n m e
  have h := congrArg φ e
  rw [_root_.map_natCast,_root_.map_natCast,← map_natCast (fixed ℚ),
    ← map_natCast (fixed ℚ) m] at h
  have hf : (fun _ : ℕ => (n:ℚ)) =ᶠ[atTop] (fun _ => (m:ℚ)) := Germ.coe_eq.mp h
  obtain ⟨i,hi⟩ := hf.exists
  exact Nat.cast_injective (R := ℚ) hi

def ClosedImage (ψ : E →+* L) : Prop :=
  let _ := ψ.toAlgebra
  ∀ w, IsAlgebraic E w → w ∈ ψ.range

theorem closed_lift {p : E[X]} (hp : p ≠ 0) (ψ : E →+* L) (hc : ClosedImage ψ)
    {w : L} (h : p.eval₂ ψ w = 0) : ∃ x : E, p.IsRoot x := by
  obtain ⟨x,rfl⟩ := hc w ⟨p,hp,h⟩
  rw [eval₂_at_apply] at h
  exact ⟨x,ψ.injective (h.trans (map_zero _).symm)⟩

theorem no_pullback [Algebra E C] [Algebra.IsAlgebraic E C] [IsAlgClosed C]
    (φ : E →+* Sequences ℚ) {F : Family k E} {Q : ℕ → Family k ℚ} (h : represents φ F Q)
    (hi : ∀ᶠ n in atTop, Irreducible (generic (Q n)))
    (hd : ∀ᶠ n in atTop, 2 ≤ (Q n).natDegree) {z : ℕ → Fin k → ℤ} (hz : dominates φ z)
    (y : ℕ → ℚ) (hy : ∀ᶠ n in atTop, (specialize (Q n) (z n)).IsRoot (y n))
    (ψ : Functions k C →+* L) (hc : ClosedImage ψ) (w : L) :
    (generic F).eval₂ (ψ.comp (changeField k (algebraMap E C))) w ≠ 0 := by
  let : CharZero E := char_zero φ
  intro he
  let τ := changeField k (algebraMap E C)
  have hp : (generic F).map τ ≠ 0 :=
    (Polynomial.map_ne_zero_iff τ.injective).mpr (generic_irreducible φ h hi).ne_zero
  obtain ⟨x,hx⟩ := closed_lift hp ψ hc (w := w) (by rw [eval₂_map];exact he)
  rw [IsRoot.def,eval_map] at hx
  exact exclude φ h hi hd hz y hy x hx

theorem rational_model [CharZero K] (φ : L →+* Sequences K)
    (Q : ℕ → Family k ℚ) (hD : ∀ n, totalDegree (Q n) ≤ D)
    (z : ℕ → Fin k → ℤ) (hz : dominates φ z)
    (hu : ∀ i : ↥(terms k D), ∃ u : L, φ u =
      emit K (fun n => algebraMap ℚ K (coordinates (Q n) i.val))) :
    ∃ E : Type, ∃ _ : Field E, ∃ ρ : E →+* Sequences ℚ, dominates ρ z ∧
      ∃ F : Family k E, represents ρ F Q := by
  let σ := algebraMap ℚ K
  let ρ := smaller σ φ
  refine ⟨descended σ φ,inferInstance,ρ,smaller_dominates σ φ hz,?_⟩
  have hx (i : ↥(terms k D)) : ∃ x, ρ x = ↑(fun n => coordinates (Q n) i.val) := by
    obtain ⟨u,hu'⟩ := hu i
    exact smaller_lift σ φ (x := u) hu'
  choose x hx' using hx
  exact family ρ Q hD x hx'

end RPH.Series
