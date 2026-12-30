module

public import RPH.BoundaryFullComplex
public import RPH.BoundaryFullDegree

@[expose] public section


/-! The same frame, translate and thin set work for the full degree
assertion over the splitting field and over the complex numbers. -/
noncomputable section
open scoped Classical
open IntermediateField RPH.Covers RPH.Constants
namespace RPH.BoundaryFull
open Boundary

variable {k r h : ℕ} {K : Type} [Field K] [NumberField K]
    {X : ℝ} {x : K} {z : ℕ → Fin k → ℤ}

def overK (f : Frame (consecutive X r) K) (b : Fin r → K) (i : Fin r) : Functions f.s K :=
  algebraMap K _ (b i) + Image.overField f (idMap K r) 0 2 (RingHom.id K) i

theorem overK_complex (f : Frame (consecutive X r) K) (b : Fin r → K) :
    (fun i => changeField f.s f.incl.toRingHom (overK f b i)) = translated f b := by
  funext i
  rw [overK,map_add,change_scalar]
  exact congrArg (_ + ·) (congrFun (map_pullback f (idMap K r) 0 2) i)

theorem splitting_degree (f : Frame (consecutive X r) K) (b : Fin r → K)
    (hs : f.s = r) (hc : AlgebraicIndependent ℂ (translated f b)) :
    AlgebraicIndependent K (overK f b) ∧
    FiniteDimensional (adjoin K (Set.range (overK f b))) (Functions f.s K) ∧
    Module.finrank (adjoin K (Set.range (overK f b))) (Functions f.s K) =
      Module.finrank (adjoin ℂ (Set.range (translated f b))) (Functions f.s ℂ) := by
  rw [← overK_complex] at hc ⊢
  have hi := change_indep f.incl.toRingHom hc
  exact ⟨hi,finite_over_image _ hi hs.le,degree_change f.incl.toRingHom hc hs.le⟩

/-- At and above the threshold the translated map of the first r
coordinates is dominant. Its degree, unchanged by complexification,
is a multiple of the full squaring degree. -/
theorem threshold [IsGalois ℚ K] (s : K →ₐ[ℚ] ℂ) (hX : 1 < X)
    (he : s x = X) (hm : IsLeast {n | Exceptional s x n} h)
    (hr : r = conjugateRank s (x^h)) (le : r ≤ k) (hz : BoundedRounding (consecutive X k) z) :
    ∃ (f : Frame (consecutive X r) K) (b : Fin r → K) (T : Set (Fin k → ℚ)),
      f.incl = s ∧ f.s = r ∧ GeometricThin ℚ T ∧
      AlgebraicIndependent ℂ (translated f b) ∧ AlgebraicIndependent K (overK f b) ∧
      (let A := adjoin K (Set.range (overK f b))
       let B := adjoin ℂ (Set.range (translated f b))
       FiniteDimensional B (Functions f.s ℂ) ∧
       2 ^ r ∣ Module.finrank B (Functions f.s ℂ) ∧
       2 ^ r ≤ Module.finrank B (Functions f.s ℂ) ∧
       2 ≤ Module.finrank B (Functions f.s ℂ) ∧
       FiniteDimensional A (Functions f.s K) ∧
       2 ^ r ∣ Module.finrank A (Functions f.s K) ∧
       2 ^ r ≤ Module.finrank A (Functions f.s K) ∧
       2 ≤ Module.finrank A (Functions f.s K) ∧
       Module.finrank A (Functions f.s K) = Module.finrank B (Functions f.s ℂ)) ∧
      {n | Occurs f h le x b z n ∧ coords ℚ (z (2*h*n)) ∈ T}.Infinite ∧
      {m | coords ℚ (z m) ∈ T}.Infinite := by
  obtain ⟨f,b,T,hf,hs,hT,hc,⟨hfin,hd,hb,h2⟩,hsub,hall⟩ :=
    complex_threshold s hX he hm hr le hz
  obtain ⟨hi,hfin',heq⟩ := splitting_degree f b hs hc
  exact ⟨f,b,T,hf,hs,hT,hc,hi,
    ⟨hfin,hd,hb,h2,hfin',heq.symm ▸ hd,heq.symm ▸ hb,heq.symm ▸ h2,heq⟩,hsub,hall⟩

end RPH.BoundaryFull
