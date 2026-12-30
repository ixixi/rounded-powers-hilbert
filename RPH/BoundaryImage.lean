module

public import RPH.BoundaryDegree
public import RPH.Linear
public import RPH.Failure

@[expose] public section


/-! Cylinder and a single translate for infinitely many square times. -/
noncomputable section
open scoped Classical
open RPH.Covers RPH.GeometricField IntermediateField
namespace RPH.Boundary
variable {k r : ℕ} {K : Type} [Field K] [NumberField K]
    {a : Fin r → ℝ} (f : Frame a K)

def first (h : r ≤ k) (w : Fin k → ℤ) := w ∘ Fin.castLE h

theorem cylinder (h : r ≤ k) {T : Set (Fin r → ℤ)} (hT : PolyThin ℚ T) :
    PolyThin ℚ (first h ⁻¹' T) := by
  let A : Matrix (Fin r) (Fin k) ℚ :=
    Matrix.of fun i j => if Fin.castLE h i = j then 1 else 0
  have ha (v : Fin k → ℚ) : A.mulVec v = v ∘ Fin.castLE h := by
    funext i
    simp [A,Matrix.mulVec,dotProduct]
  have hs : Function.Surjective A.mulVec := by
    intro w
    obtain ⟨v,hv⟩ := (Fin.castLE_injective h).surjective_comp_right w
    exact ⟨v,(ha v).trans hv⟩
  apply PolyThin.subset (Linear.thin_pull A 0 hs hT)
  intro v hv
  exact ⟨first h v,hv,by rw [ha,add_zero];rfl⟩

theorem constant_fiber {A : Type} (u : ℕ → A) (hu : (Set.range u).Finite) :
    ∃ b : A, {n : ℕ | u n = b}.Infinite := by
  have : Finite (Set.range u) := hu
  obtain ⟨b,hb⟩ := Finite.exists_infinite_fiber (Set.rangeFactorization u)
  refine ⟨b.val,?_⟩
  have h : (Set.rangeFactorization u ⁻¹' {b}).Infinite := by
    exact Set.infinite_coe_iff.mp hb
  exact h.mono fun n hn => congrArg Subtype.val (show Set.rangeFactorization u n = b from hn)

abbrev idMap (K : Type) [Field K] (r : ℕ) := (LinearMap.id : (Fin r → K) →ₗ[K] (Fin r → K))

def translated (b : Fin r → K) (i : Fin r) :=
  algebraMap ℂ (Coordinate.F f.s) (f.incl (b i)) + f.pullback (idMap K r) 0 2 i

def degree {s : ℕ} (n : ℕ) (Z : Fin r → Coordinate.F s) : Prop :=
  AlgebraicIndependent ℂ Z →
    let T := adjoin ℂ (Set.range Z)
    FiniteDimensional T (Coordinate.F s) ∧
    n ^ s ∣ Module.finrank T (Coordinate.F s) ∧
    n ^ s ≤ Module.finrank T (Coordinate.F s)

theorem index (hs : f.s ≤ r) (b : Fin r → K) :
    degree 2 (translated f b) := by
  have e : translated f b =
      (fun i => algebraMap ℂ (Coordinate.F f.s) (f.incl (b i)) +
        upward (by decide : 0 < 2) (f.pullback (idMap K r) 0 1 i)) := by
    funext i
    unfold translated
    rw [pullbacks f (idMap K r) 0 (by decide : 0 < 2)]
    rfl
  rw [e]
  exact power_degree (f.pullback (idMap K r) 0 1) (fun i => f.incl (b i)) (by decide : 0 < 2) hs

theorem fixed_image (hs : 0 < f.s) (hr : f.s ≤ r) (hw : f.W 0 = ⊥)
    {z : ℕ → Fin r → ℤ} (hz : BoundedRounding a z) :
    ∃ b : Fin r → K, PolyThin ℚ (f.imageSet (idMap K r) 0 2 b) ∧
      {n : ℕ | f.shift (idMap K r) 0 z (n*2) = b ∧
        z (f.M * (n*2)) ∈ f.imageSet (idMap K r) 0 2 b}.Infinite := by
  have hk : LinearMap.ker (idMap K r) = f.W 0 := by rw [hw,LinearMap.ker_id]
  have hf := f.finite_shifts (idMap K r) hk hz
  obtain ⟨b,hb⟩ := constant_fiber (fun n => f.shift (idMap K r) 0 z (n*2))
    (hf.subset (by rintro _ ⟨n,rfl⟩; exact ⟨n*2,rfl⟩))
  have hrat : Frame.RationalProjection (idMap K r) := by
    intro i j
    by_cases h : j = i
    · exact ⟨1,by simp [idMap,h]⟩
    · exact ⟨0,by simp [idMap,h]⟩
  obtain ⟨E,_,_,ht⟩ := Constants.image_thin f 0 f.pos r (idMap K r)
    (fun x => ⟨x,rfl⟩) hrat hk 2 (by decide) (f.square_failure _ _ hs hr) b
  refine ⟨b,Descent.thin_descent _ E _ ht, hb.mono fun n hn => ⟨hn,?_⟩⟩
  change f.shift (idMap K r) 0 z (n*2) = b at hn
  rw [← hn]
  exact f.progression_mem _ _ _ z n

end RPH.Boundary

