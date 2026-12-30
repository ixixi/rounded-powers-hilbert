module

public import RPH.BasePointsAffine
public import RPH.BasePointsProjective

@[expose] public section


/-! Every fixed projective embedding has small height on the same
sequence, even if the generic point lies on some coordinate hyperplanes. -/
noncomputable section
open Filter CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.GenericGerms RPH.Parameters RPH.GenericIndependence
open scoped Classical Topology
namespace RPH.ModelHeight.Base
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Base.ring Base.alg Base.ft Base.dom Base.integral Base.op
open ProjectiveCoordinates
variable {K E I J : Type} [Field K] [NumberField K] [Field E] {ρ : K →+* E} {x : I → E}
    (B : Base ρ x) {φ : E →+* Sequences K} {b : ℕ → B.R →ₐ[K] K} {m : ℕ → ℕ}

omit [NumberField K] in
theorem parameter_values [Finite I] (hb : B.Realizes φ b) (u : ℕ → I → K)
    (hu : ∀ i, φ (x i) = emit K (fun n => u n i)) :
    ∀ᶠ n in atTop, ∀ i, (chartPoint B.i B.hi (b n)).val ≫ B.q i =
      atValue (u n i) ≫ RPH.ProjectiveLine.chart := by
  filter_upwards [B.coordinates hb u hu] with n hn
  intro i
  change (pull (b n).toRingHom ≫ B.i) ≫ B.q i = _
  rw [Category.assoc,B.hq,← Category.assoc,atValue_map,← hn]
  rfl

/-- The pivot is any coordinate nonzero at the generic parameter.
The logarithmic height uses the entire normalized homogeneous tuple. -/
theorem on_chart [Finite J] (hb : B.Realizes φ b) (hs : SmallMap m φ)
    (g : B.X ⟶ projectiveSpace J) (j : J) (hj : supp (B.fieldPoint ≫ g) ∈ ProjectiveCoordinates.chart j) :
    ∃ w : ℕ → J → K,
      ProjectiveCoordinates.normalized (B.fieldPoint ≫ g) j hj j = 1 ∧
      (∀ i, emit K (fun n => w n i) = φ (ProjectiveCoordinates.normalized (B.fieldPoint ≫ g) j hj i)) ∧
      (∀ᶠ n in atTop, let p := (chartPoint B.i B.hi (b n)).val ≫ g
        ∃ hn : supp p ∈ ProjectiveCoordinates.chart j, w n = ProjectiveCoordinates.normalized p j hn ∧
          w n j = 1 ∧ height p = Height.logHeight (w n)) ∧
      Sublinear m (fun n => Height.logHeight (w n)) := by
  let _ := Fintype.ofFinite J
  obtain ⟨w,he,hv,hw⟩ := B.affine_height g hb hs (ProjectiveCoordinates.affine j) hj (ProjectiveCoordinates.coordinate j)
  refine ⟨w,ProjectiveCoordinates.pivot _ _ _,he,?_,hw⟩
  filter_upwards [hv] with n hn
  obtain ⟨hn,hn'⟩ := hn
  let p := (chartPoint B.i B.hi (b n)).val ≫ g
  have ht : w n = ProjectiveCoordinates.normalized p j hn := funext hn'
  exact ⟨hn,ht,(congrFun ht j).trans (ProjectiveCoordinates.pivot p j hn),
    (ProjectiveCoordinates.height_eq p j hn).trans (congrArg Height.logHeight ht.symm)⟩

/-- In particular this holds for the second component of any fixed
closed immersion into a relative projective space over the number field. -/
theorem projective_height [Finite J] (hb : B.Realizes φ b) (hs : SmallMap m φ)
    (g : B.X ⟶ projectiveSpace J) :
    Sublinear m (fun n => height ((chartPoint B.i B.hi (b n)).val ≫ g)) := by
  obtain ⟨j,hj⟩ := ProjectiveCoordinates.cover (supp (B.fieldPoint ≫ g))
  obtain ⟨w,_,_,he,hw⟩ := B.on_chart hb hs g j hj
  refine Tendsto.congr' ?_ hw
  filter_upwards [he] with n hn
  obtain ⟨_,_,_,h⟩ := hn
  exact congrArg (· / (m n : ℝ)) h.symm

/-- Points are fixed before the exceptional subsets and embeddings. -/
theorem small_points (hc : ∀ c, φ (ρ c) = emit K (fun _ => c)) (hs : SmallMap m φ) :
    ∃ b : ℕ → B.R →ₐ[K] K, B.Realizes φ b ∧
      (∀ Z : Set B.X, IsClosed Z → Z ≠ Set.univ →
        ∀ᶠ n in atTop, supp (chartPoint B.i B.hi (b n)).val ∉ Z) ∧
      ∀ (J : Type) [Finite J] (g : B.X ⟶ projectiveSpace J),
        Sublinear m (fun n => height ((chartPoint B.i B.hi (b n)).val ≫ g)) := by
  obtain ⟨b,hb⟩ := B.points hc
  exact ⟨b,hb,B.avoids hb,fun _ _ g => B.projective_height hb hs g⟩

end RPH.ModelHeight.Base
