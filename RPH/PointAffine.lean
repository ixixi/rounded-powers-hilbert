module

public import RPH.PointAffineField
public import RPH.PointComparison

@[expose] public section


/-! Thin inverse images under surjective affine maps on all field-valued points. -/
noncomputable section
open Polynomial Matrix
namespace RPH.PointAffine
open RPH.Pointwise

variable {K : Type} [Field K] {k l : ℕ}
variable (A : Matrix (Fin l) (Fin k) K) (b : Fin l → K)

/-- Substitution agrees with point evaluation, including nonintegral points. -/
theorem eval_pull (v : Fin k → K) :
    (MvPolynomial.eval v).comp (Linear.pull A b) = MvPolynomial.eval (A.mulVec v + b) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [Linear.pull]
  · intro i
    simp [Linear.pull, Matrix.mulVec, dotProduct]

theorem test_pull (hs : Function.Surjective A.mulVec) {T : Set (Fin l → K)}
    (ht : Test K T) : Test K ((fun v => A.mulVec v + b) ⁻¹' T) := by
  have inj := pull_injective A b hs
  induction ht with
  | closed P hP =>
    refine .subset (.closed (Linear.pull A b P) ((map_ne_zero_iff _ inj).mpr hP)) ?_
    intro v hv
    exact (DFunLike.congr_fun (eval_pull A b v) P).trans hv
  | cover F hi hd =>
    refine .subset (.cover (F.map (Linear.pull A b)) (irreducible_generic A b hs F hi)
      (by rwa [natDegree_map_eq_of_injective inj])) ?_
    rintro v ⟨y,hy⟩
    refine ⟨y,?_⟩
    change ((F.map (Linear.pull A b)).map (MvPolynomial.eval v)).IsRoot y
    rw [Polynomial.map_map,eval_pull]
    exact hy
  | union _ _ h₁ h₂ => exact .union h₁ h₂
  | subset _ h ih => exact .subset ih (Set.preimage_mono h)

/-- The entire inverse image is thin, with no restriction on the points
of the source and no characteristic assumption on the field. -/
theorem thin_pull (hs : Function.Surjective A.mulVec) {T : Set (Fin l → K)}
    (ht : Covers.GeometricThin K T) :
    Covers.GeometricThin K ((fun v => A.mulVec v + b) ⁻¹' T) :=
  comparison.mpr (test_pull A b hs (comparison.mp ht))

theorem thin_pull_of_rank (ha : A.rank = l) {T : Set (Fin l → K)}
    (ht : Covers.GeometricThin K T) :
    Covers.GeometricThin K ((fun v => A.mulVec v + b) ⁻¹' T) := by
  apply thin_pull A b _ ht
  rw [Matrix.mulVec_surjective_iff_rank_eq_card,Fintype.card_fin,ha]

/-- In particular, one can pull a thin set back from the first l
coordinates of a longer tuple. -/
theorem thin_initial (h : l ≤ k) {T : Set (Fin l → K)} (ht : Covers.GeometricThin K T) :
    Covers.GeometricThin K ((fun v : Fin k → K => v ∘ Fin.castLE h) ⁻¹' T) := by
  let M : Matrix (Fin l) (Fin k) K := Matrix.of fun i j => if Fin.castLE h i = j then 1 else 0
  have hm : M.mulVec = (fun v => v ∘ Fin.castLE h) := by
    funext v i
    simp [M,Matrix.mulVec,dotProduct]
  have hs : Function.Surjective M.mulVec := by
    rw [hm]
    exact (Fin.castLE_injective h).surjective_comp_right
  simpa only [hm,add_zero] using thin_pull M 0 hs ht

/-- The finite collection of possible translations may be chosen once
for the whole sequence and used for every geometric thin set. -/
theorem uh_of_finite_offsets {z : ℕ → Fin k → ℤ} {w : ℕ → Fin l → ℤ}
    (hz : Covers.UH K z) (ha : A.rank = l)
    (hb : (Set.range fun m => Covers.coords K (w m) - A.mulVec (Covers.coords K (z m))).Finite) :
    Covers.UH K w := by
  intro T ht
  have h := hb.biUnion fun c _ => hz _ (thin_pull_of_rank A c ha ht)
  apply h.subset
  intro m hm
  refine Set.mem_biUnion (Set.mem_range_self m) ?_
  change A.mulVec (Covers.coords K (z m)) +
    (Covers.coords K (w m) - A.mulVec (Covers.coords K (z m))) ∈ T
  rwa [add_sub_cancel]

theorem uh_rounded (M : Matrix (Fin l) (Fin k) ℚ)
    (a : Fin k → ℝ) (w : ℕ → Fin l → ℤ) (hw : Linear.RoundedCombination M a w)
    (hz : Covers.UH ℚ (floorSeq a)) (ha : M.rank = l) : Covers.UH ℚ w :=
  uh_of_finite_offsets M hz ha (Linear.rounded_offset M a w hw)

end RPH.PointAffine
