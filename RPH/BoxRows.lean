module

public import RPH.BoxCost

@[expose] public section


/-! Logarithmic estimates on both the untranslated and translated bases. -/
noncomputable section
open NumberField Filter Module Height RPH.Moving RPH.Parameters RPH.GenericGerms
open RPH.GenericIndependence RPH.GenericBounds RPH.Laurent
open scoped Classical Topology
namespace RPH.Box
variable {K E Ω J : Type} [Field K] [NumberField K] [Field E]
  [Field Ω] [Fintype J] {m : ℕ → ℕ} {S : Finset (FinitePlace K)}

def limitCost [Nonempty J] (S : Finset (FinitePlace K)) (m : ℕ → ℕ)
    (θ : Ω →+* Sequences K) (G : Sequences K →ₗ[K] (ℕ → K)) (b : J → Ω)
    (v : Moving.Place S) : ℝ := limsup (upper m S G (θ ∘ b) v) atTop

theorem product_upper [Nonempty J] (θ : Ω →+* Sequences K)
    (hg : ∀ x, Growth m (θ x)) (G : Sequences K →ₗ[K] (ℕ → K))
    (hG : ∀ y, emit K (G y) = y) (v : Moving.Place S)
    (b : J → Ω) (hb : ∀ j, b j ≠ 0) (i : J) {y : Ω} (hy : y ≠ 0) {W : ℝ}
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, localLog v (G (θ y) n) / (m n:ℝ) ≤ W + ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, localLog v (G (θ (y * b i)) n) / (m n:ℝ) ≤
      W + limitCost S m θ G b v + ε := by
  have hw (x : Ω) (hx : x ≠ 0) : ∀ᶠ n in atTop, G (θ x) n ≠ 0 :=
    unit_nonzero (by rw [hG];exact (isUnit_iff_ne_zero.mpr hx).map θ)
  have he : G (θ (y*b i)) =ᶠ[atTop] G (θ y) * G (θ (b i)) := emit_eq.mp (by
    rw [map_mul (emit K),hG,hG,hG,map_mul])
  have hb' := upper_spec (θ ∘ b) (fun j => (isUnit_iff_ne_zero.mpr (hb j)).map θ)
    (fun j => hg _) G hG v i (half_pos hε)
  filter_upwards [hw y hy,hw (b i) (hb i),he,hu _ (half_pos hε),hb'] with n hx hi he hu hb'
  rw [he,Pi.mul_apply,localLog_mul _ hx hi,add_div]
  change localLog v (G (θ (b i)) n) / (m n:ℝ) ≤ limitCost S m θ G b v + ε/2 at hb'
  linarith

namespace Data
variable {s l L : ℕ} [Algebra (FractionRing (RingOf E s l)) Ω]
  [Algebra E Ω] [IsScalarTower E (FractionRing (RingOf E s l)) Ω]
  [Algebra (RingOf E s l) Ω] [IsScalarTower (RingOf E s l) (FractionRing (RingOf E s l)) Ω]
  {D : Data s l E J Ω}
local notation "R₀" => RingOf E s l
local notation "T₀" => FractionRing (RingOf E s l)

theorem Chart.explicit_row (C : D.Chart L) (B : ℕ) (x : C.Index B) :
    (C.imageBasis B x).val =
      algebraMap R₀ Ω (C.τ.symm (AddMonoidAlgebra.single x.2.val 1)) * blocks D.b D.ζ x.1 := by
  rw [C.basis_element,Algebra.smul_def,← IsScalarTower.algebraMap_apply R₀ T₀ Ω]

theorem Chart.finite_cost (O : D.Chart L) (ho : O.τ = AlgEquiv.refl) (B : ℕ)
    (θ : Ω →+* Sequences K) (G : Sequences K →ₗ[K] (ℕ → K))
    (hG : ∀ y, emit K (G y) = y)
    (hR : ∀ x : R₀, algebraMap R₀ Ω x ≠ 0 → Low S m (θ (algebraMap R₀ Ω x)))
    (hb : ∀ j, Low S m (θ (D.b j))) (hz : Low S m (θ D.ζ)) :
    Sublinear m (fun n => outsidePlus S (fun i => G (θ (O.imageBasis B i)) n)) := by
  let := O.inhabited B
  have hne (i : O.Index B) : (O.imageBasis B i).val ≠ 0 :=
    fun e => (O.imageBasis B).ne_zero i (Subtype.ext e)
  apply fee_family
  · intro i
    exact unit_nonzero (by rw [hG]; exact (isUnit_iff_ne_zero.mpr (hne i)).map θ)
  intro i
  refine (show Low S m (θ (O.imageBasis B i)) from ?_) _ (hG _)
  have hi := hne i
  rw [O.explicit_row] at hi ⊢
  rw [map_mul]
  apply low_mul ((isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hi)).map θ)
    ((isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hi)).map θ)
  · rw [ho] at hi ⊢; exact hR _ (left_ne_zero_of_mul hi)
  · cases he : i.1 with
    | none => exact hz
    | some j => exact hb j

theorem Chart.upper_cost [Nonempty J] (C : D.Chart L) (B : ℕ)
    (θ : Ω →+* Sequences K) (hg : ∀ x, Growth m (θ x)) (hz : D.ζ ≠ 0)
    (G : Sequences K →ₗ[K] (ℕ → K)) (hG : ∀ y, emit K (G y) = y)
    (v : Moving.Place S)
    (hu : ∀ x, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, localLog v
      (G (θ (algebraMap R₀ Ω (C.τ.symm (AddMonoidAlgebra.single x 1)))) n) /
      (m n:ℝ) ≤ C.w x + ε)
    (i : C.Index B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, localLog v (G (θ (C.imageBasis B i)) n) / (m n:ℝ) ≤
      C.charge B (limitCost S m θ G D.b v)
        (limitCost S m θ G (fun _ : Unit => D.ζ) v) i + ε := by
  have hi : (C.imageBasis B i).val ≠ 0 := fun e => (C.imageBasis B).ne_zero i (Subtype.ext e)
  rw [C.explicit_row] at hi
  simp only [C.explicit_row,Chart.charge]
  have hn := left_ne_zero_of_mul hi
  rcases i with ⟨i,x⟩
  cases i with
  | none => exact product_upper θ hg G hG v (fun _ : Unit => D.ζ) (fun _ => hz) () hn (hu _) hε
  | some j => exact product_upper θ hg G hG v D.b D.b.ne_zero j hn (hu _) hε

end Data
end RPH.Box
