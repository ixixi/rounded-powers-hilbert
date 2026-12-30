module

public import RPH.ModelHeightLocal
public import RPH.Small

@[expose] public section


/-! The growth estimates used on the projective model. Rational
coordinates belong to the corresponding subfield of the germs. -/
noncomputable section
open Filter NumberField Height RPH.Projection RPH.Moving RPH.Parameters
open RPH.GenericIndependence RPH.GenericGerms RPH.GenericBounds
open RPH.GenericTranslation RPH.GenericPositive RPH.GenericLinear RPH.Box
open scoped Classical Topology
namespace RPH.ModelHeight

variable {K E Ω I : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    [Fintype I] {m : ℕ → ℕ}

theorem tuple_small {φ : E →+* Sequences K} (hs : SmallMap m φ)
    (x : ℕ → I → K) (h : ∀ i, ∃ b, φ b = emit K (fun n => x n i)) :
    Sublinear m (fun n => logHeight (x n)) := by
  refine Small.tuple_height x fun i => ?_
  obtain ⟨b,hb⟩ := h i
  exact hs b _ hb

theorem tuple_growth (hm : StrictMono m) {τ : Ω →+* Sequences K} (hg : ∀ b, Growth m (τ b))
    (x : ℕ → I → K) (h : ∀ i, ∃ b, τ b = emit K (fun n => x n i)) :
    linearGrowth m (fun n => logHeight (x n)) := by
  refine linear_mono (IntegralObservation.sum_linear hm (u := fun i n => logHeight₁ (x n i))
    (fun i => ?_)) (fun _ => Bounds.tuple_bound _)
  obtain ⟨b,hb⟩ := h i
  exact hg b _ hb.symm

theorem scaled_growth (hm : StrictMono m) {x y : ℕ → ℝ} (hx : linearGrowth m x)
    (D : ℝ) (hD : 0 ≤ D) (h : ∀ᶠ n in atTop, y n ≤ D * (1 + x n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, y n ≤ C * m n := by
  obtain ⟨C,hC,hc⟩ :=
    linear_scale (linear_add (linear_of_small (sublinear_const hm 1)) hx) hD
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,h,hm.tendsto_atTop.eventually (eventually_gt_atTop 0)] with n h₁ h₂ h₃
  exact h₂.trans ((div_le_iff₀ (by exact_mod_cast h₃ : (0 : ℝ) < m n)).mp h₁)

theorem sum_small {f : I → ℕ → ℝ} (hf : ∀ i, Sublinear m (f i)) :
    Sublinear m (fun n => ∑ i, f i n) := by
  unfold Sublinear at *
  simpa [Finset.sum_div] using tendsto_finsetSum Finset.univ (fun i _ => hf i)

variable {k l p c : ℕ} {a : ℕ → Fin k → ℝ} (f : LocalFrame a K) (P : Split (f.W c) p l)
    (z : ℕ → Fin k → ℤ) (S : Finset (FinitePlace K))

def chartIndex (w : Moving.Place S) : RPH.Place K := (represents_all f w).choose

def penalty (m : ℕ → ℕ) (w : Moving.Place S) (n : ℕ) : ℝ :=
  weight w * ∑ j : Fin l, Real.posLog (absolute w (atU f P z (m n) (chartIndex f S w) j))

theorem penalty_small (hm : StrictMono m)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c)))) (w : Moving.Place S) :
    Sublinear m (penalty f P z S m w) := by
  unfold penalty
  apply Sublinear.const_mul
  apply sum_small
  intro j
  have hu := translated_small f P hm z he (chartIndex f S w) (Pi.single j 1)
  have hv : absolute w = placeOf f (chartIndex f S w) := (represents_all f w).choose_spec
  have hp (u : Fin l → K) : powProduct u (Pi.single j 1) = u j := by
    rw [powProduct,Finset.prod_eq_single j]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  simpa only [GenericLocal.LocallySmall,hp,← hv] using hu

end RPH.ModelHeight
