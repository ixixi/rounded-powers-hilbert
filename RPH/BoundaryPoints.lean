module

public import RPH.BoundaryPointsImage
public import RPH.PointAffine
public import RPH.PointDescent

@[expose] public section


/-! The thin image of all torus points at the finite threshold, its cylinder,
and the same visits on restriction to rational points. -/

noncomputable section
open scoped Classical
open IntermediateField RPH.Covers
namespace RPH.BoundaryPoints
open Boundary BoundaryFull

variable {k r h : ℕ} {K : Type} [Field K] [NumberField K]
    {X : ℝ} {x : K} {z : ℕ → Fin k → ℤ}

section
variable (f : Frame (consecutive X r) K) (b : Fin r → K) (le : r ≤ k)

/-- The first r coordinates belong to the image. All others are free. -/
def cylinder : Set (Fin k → K) :=
  (fun v : Fin k → K => v ∘ Fin.castLE le) ⁻¹' torusImage f b

/-- The rational points whose images in the splitting field belong to the cylinder. -/
def rational : Set (Fin k → ℚ) :=
  Pointwise.Extension.includePoint K ⁻¹' cylinder f b le

theorem thin_cylinder (ht : GeometricThin K (torusImage f b)) :
    GeometricThin K (cylinder f b le) :=
  PointAffine.thin_initial le ht

theorem thin_rational (ht : GeometricThin K (cylinder f b le)) :
    GeometricThin ℚ (rational f b le) :=
  Pointwise.Extension.descent ht

theorem rational_iff (w : Fin k → ℤ) :
    coords ℚ w ∈ rational f b le ↔ first le w ∈ f.imageSet (idMap K r) 0 2 b := by
  change Pointwise.Extension.includePoint K (coords ℚ w) ∘ Fin.castLE le ∈ torusImage f b ↔ _
  have he : Pointwise.Extension.includePoint K (coords ℚ w) ∘ Fin.castLE le =
      coords K (first le w) := by
    funext i
    simp [Pointwise.Extension.includePoint,coords,first]
  rw [he,lattice_iff]

/-- Intersecting with the restriction of the whole cylinder preserves every
occurrence of the given shift and power sum. -/
theorem same_times (h : ℕ) (x : K) (z : ℕ → Fin k → ℤ) (T : Set (Fin k → ℚ)) :
    {n | Occurs f h le x b z n ∧ coords ℚ (z (2*h*n)) ∈ T ∩ rational f b le} =
      {n | Occurs f h le x b z n ∧ coords ℚ (z (2*h*n)) ∈ T} := by
  ext n
  exact ⟨fun hn => ⟨hn.1,hn.2.1⟩,
    fun hn => ⟨hn.1,hn.2,(rational_iff f b le _).mpr hn.1.2.1⟩⟩

end

/-- At and above the threshold, the actual function field degree gives thinness
of the full image over K. The same frame, shift and infinite set of times give
visits to its rational cylinder and to the original thin set simultaneously. -/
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
      {m | coords ℚ (z m) ∈ T}.Infinite ∧
      GeometricThin K (torusImage f b) ∧
      GeometricThin K (cylinder f b le) ∧ GeometricThin ℚ (rational f b le) ∧
      {n | Occurs f h le x b z n ∧ coords ℚ (z (2*h*n)) ∈ T ∩ rational f b le}.Infinite ∧
      {m | coords ℚ (z m) ∈ T ∩ rational f b le}.Infinite := by
  obtain ⟨f,b,T,hf,hs,hT,hc,hi,hd,hsub,hall⟩ :=
    BoundaryFull.threshold s hX he hm hr le hz
  have ht := thin_image f b hi (by
    obtain ⟨_,_,_,_,_,_,_,hdK,_⟩ := hd
    exact hdK)
  have hu := thin_cylinder f b le ht
  have hv := thin_rational f b le hu
  have htimes :
      {n | Occurs f h le x b z n ∧ coords ℚ (z (2*h*n)) ∈ T ∩ rational f b le}.Infinite := by
    rwa [same_times]
  refine ⟨f,b,T,hf,hs,hT,hc,hi,hd,hsub,hall,ht,hu,hv,htimes,?_⟩
  have hp : 0 < h := hm.1.1
  have hinj : Function.Injective (fun n : ℕ => 2*h*n) :=
    fun _ _ e => Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2*h) e
  apply (htimes.image hinj.injOn).mono
  rintro _ ⟨n,hn,rfl⟩
  exact hn.2

/-- The restriction of the full cylinder itself witnesses failure over ℚ. -/
theorem failure [IsGalois ℚ K] (s : K →ₐ[ℚ] ℂ) (hX : 1 < X)
    (he : s x = X) (hm : IsLeast {n | Exceptional s x n} h)
    (hr : r = conjugateRank s (x^h)) (le : r ≤ k) (hz : BoundedRounding (consecutive X k) z) :
    ¬ UH ℚ z := by
  obtain ⟨f,b,T,_,_,_,_,_,_,_,_,_,_,hq,_,hinf⟩ := threshold s hX he hm hr le hz
  intro hu
  exact hinf ((hu (rational f b le) hq).subset fun _ h => h.2)

end RPH.BoundaryPoints
