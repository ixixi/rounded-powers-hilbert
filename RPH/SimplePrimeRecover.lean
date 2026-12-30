module

public import RPH.SimplePrimeRank

@[expose] public section


/-! Row independence under the invertible change back to the original parameters. -/
noncomputable section
open scoped Classical
open RPH.Projection RPH.GenericBack RPH.Sparse Finset MvPolynomial
namespace RPH.SimplePrime
variable {K R : Type} [Field K] [NumberField K] [CommRing R] {k p l s : ℕ}
  {W : Submodule K (Fin k → K)} (P : Split W p l) (φ : K →+* R) (b : Fin k → R)

def leftRow (j : Fin p) : R := ∑ i, b i * φ (undo P (Pi.single j 1,0) i)
def rightRow (j : Fin l) : R := ∑ i, b i * φ (undo P (0,Pi.single j 1) i)

theorem recover_dot (Y : Fin p → R) (Z : Fin l → R) :
    ∑ i, b i * recover P φ Y Z i =
      (∑ j, leftRow P φ b j * Y j) + ∑ j, rightRow P φ b j * Z j := by
  simp only [recover,mul_add,sum_add_distrib,mul_sum,← mul_assoc,leftRow,rightRow,sum_mul]
  exact congrArg₂ (· + ·) sum_comm sum_comm

theorem recover_divides {q : R} (hl : ∀ j, q ∣ leftRow P φ b j)
    (hr : ∀ j, q ∣ rightRow P φ b j) (i : Fin k) : q ∣ b i := by
  let x : Fin k → K := Pi.single i 1
  have h : q ∣ ∑ t, b t * recover P φ (φ ∘ P.π x) (φ ∘ x ∘ P.pick) t := by
    rw [recover_dot]
    exact dvd_add (dvd_sum fun j _ => dvd_mul_of_dvd_left (hl j) _)
      (dvd_sum fun j _ => dvd_mul_of_dvd_left (hr j) _)
  simp only [recover_apply] at h
  rw [sum_eq_single i (fun j _ hji => by simp [x,hji]) (by simp)] at h
  simpa [x] using h

theorem diff_recover (d : R →+ R) (hd : ∀ x y, d (x * y) = d x * y + x * d y)
    (hc : ∀ x, d (φ x) = 0) (Y : Fin p → R) (Z : Fin l → R) (i : Fin k) :
    d (recover P φ Y Z i) = recover P φ (d ∘ Y) (d ∘ Z) i := by
  simp only [recover,map_add,map_sum,hd,hc,zero_mul,zero_add,Function.comp_apply]

theorem recover_detect (ψ : K →+* Mixed s l)
    (hc : ∀ i x, partialD i (ψ x) = 0)
    (Y : Fin p → Sparse.R s) (hY : Robust (grad ∘ Y))
    (v : Fin k → Mixed s l) {q : Mixed s l} (hq : q = 0 ∨ Prime q)
    (h : ∀ i, q ∣ ∑ j, v j * partialD i (recover P ψ (C ∘ Y) X j)) :
    ∀ j, q ∣ v j := by
  have step (i : Fin s ⊕ Fin l) :
      q ∣ (∑ j, leftRow P ψ v j * partialD i (C (Y j))) +
        ∑ j, rightRow P ψ v j * partialD i (X j) := by
    simpa only [diff_recover P ψ _ (partialD_mul i) (hc i),recover_dot,Function.comp_apply]
      using h i
  apply recover_divides P ψ v
  · apply detect_mixed hY hq
    intro i
    have hs := step (.inl i)
    simp only [partialD,Sum.elim_inl,torusD_C,torusD_X,mul_zero,sum_const_zero,add_zero] at hs
    exact hs
  · intro j
    have hs := step (.inr j)
    change q ∣ (∑ t, leftRow P ψ v t * pderiv j (C (Y t))) +
      ∑ t, rightRow P ψ v t * pderiv j (X t) at hs
    simpa [pderiv_X,Pi.single_apply] using hs

end RPH.SimplePrime
