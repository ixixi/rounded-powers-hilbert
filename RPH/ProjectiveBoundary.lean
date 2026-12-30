module

public import RPH.ProjectiveTransition
public import RPH.ProjectiveCount

@[expose] public section


/-! On an integral model the use of two coordinates t, t⁻¹ in the
counting model gives precisely the zero and infinity boundary for t.
Only the affine coordinates are allowed to vanish. -/
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
open RPH.ModelHeight RPH.Laurent RPH.GenericLaurent
namespace RPH.ProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra chart_open

variable {R : Type} [CommRing R] {Y : Scheme.{0}} [IsReduced Y]
    (i : affine R ⟶ Y) [IsDominant i]

theorem inverse_boundary (q w : Y ⟶ line) (r s : R) (hrs : r * s = 1)
    (hq : i ≫ q = atValue r ≫ chart) (hw : i ≫ w = atValue s ≫ chart)
    (y : Y) (hy : q y ∈ Set.range chart) :
    w y ∈ Set.range chart ↔ q y ∈ Proj.basicOpen (grade 1) other := by
  let U := q ⁻¹ᵁ chart.opensRange
  have hu : Set.range i ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z,rfl⟩
    change (i ≫ q) z ∈ Set.range chart
    rw [hq]
    exact ⟨atValue r z,rfl⟩
  let j := IsOpenImmersion.lift U.ι i hu
  have hj : j ≫ U.ι = i := IsOpenImmersion.lift_fac _ _ _
  have : IsDominant (j ≫ U.ι) := by rw [hj]; infer_instance
  have := IsDominant.of_comp_of_isOpenImmersion j U.ι
  have he : Set.range (U.ι ≫ q) ⊆ Set.range chart := by
    rintro _ ⟨z,rfl⟩
    exact z.property
  let a := IsOpenImmersion.lift chart (U.ι ≫ q) he
  have ha : a ≫ chart = U.ι ≫ q := IsOpenImmersion.lift_fac _ _ _
  have hja : j ≫ a = atValue r := by
    rw [← cancel_mono chart,Category.assoc,ha,← Category.assoc,hj,hq]
  have h : U.ι ≫ w = a ≫ reverseChart := by
    apply ext_of_isDominant j
    rw [← Category.assoc,hj,hw,← Category.assoc,hja,reciprocal s r (by rw [mul_comm,hrs])]
  let z : U := ⟨y,hy⟩
  change (U.ι ≫ w) z ∈ chart.opensRange ↔ (U.ι ≫ q) z ∈ Proj.basicOpen (grade 1) other
  rw [h,← ha,chart_range]
  change a z ∈ reverseChart ⁻¹ᵁ Proj.basicOpen (grade 1) (pivot 1) ↔
    a z ∈ chart ⁻¹ᵁ Proj.basicOpen (grade 1) other
  rw [exchange]

variable {s l : ℕ}

theorem coordinate_units {E Ω : Type} [Field E] [Field Ω]
    [Algebra (RingOf E s l) Ω] (ι : R →+* Ω) (hι : Function.Injective ι)
    (u : Index s l → R)
    (hu : ∀ b, ι (u b) = algebraMap (RingOf E s l) Ω (monomial E s l b)) (a : Fin s) :
    u (.inl (a,true)) * u (.inl (a,false)) = 1 := by
  apply hι
  rw [map_mul,hu,hu,← map_mul,map_one]
  have e : direction (a,true) + direction (a,false) = 0 := by
    ext j
    by_cases h : j = a <;> simp [direction,h]
  have h0 : exponent (direction (a,true)) (0 : Fin l → ℕ) +
      exponent (direction (a,false)) 0 = 0 := by
    change exponent (direction (a,true) + direction (a,false)) (0 + 0 : Fin l → ℕ) = 0
    rw [e,zero_add]
    rfl
  change algebraMap (RingOf E s l) Ω
    (torusMon E l (direction (a,true)) * torusMon E l (direction (a,false))) = 1
  rw [torusMon,torusMon,AddMonoidAlgebra.single_mul_single,h0,one_mul,
    ← AddMonoidAlgebra.one_def,map_one]

theorem interior (u : Index s l → R) (hu : ∀ a, u (.inl (a,true)) * u (.inl (a,false)) = 1)
    (q : Index s l → (Y ⟶ line)) (hq : ∀ b, i ≫ q b = atValue (u b) ≫ chart) :
    commonOpen q (fun _ => chart) =
      {y | (∀ a, q (.inl (a,true)) y ∈ Proj.basicOpen (grade 1) (pivot 1 * other)) ∧
        ∀ j, q (.inr j) y ∈ Proj.basicOpen (grade 1) (pivot 1)} := by
  rw [Proj.basicOpen_mul,← chart_range]
  ext y
  have h (a : Fin s) (h : q (.inl (a,true)) y ∈ Set.range chart) :=
    inverse_boundary i _ _ _ _ (hu a) (hq _) (hq _) y h
  constructor
  · intro H
    exact ⟨fun a => ⟨H _,(h a (H _)).mp (H _)⟩,fun _ => H _⟩
  · rintro ⟨Ht,Hz⟩ (⟨a, _ | _⟩ | j)
    · exact (h a (Ht a).1).mpr (Ht a).2
    · exact (Ht a).1
    · exact Hz j

/-- Applied to the affine input for a chart on the resolution. In the
zero-dimensional torus or affine case the respective family is empty. -/
theorem support {R E Ω : Type} [Field E] [Field Ω] [CommRing R] [IsDomain R]
    [Algebra (RingOf E s l) Ω] {Z : Scheme.{0}} [AlgebraicGeometry.IsIntegral Z]
    (j : affine R ⟶ Z) [IsOpenImmersion j] (ι : R →+* Ω) (hι : Function.Injective ι)
    (u : Index s l → R)
    (hu : ∀ b, ι (u b) = algebraMap (RingOf E s l) Ω (ModelHeight.monomial E s l b))
    (q : Index s l → (Z ⟶ line)) (hq : ∀ b, j ≫ q b = atValue (u b) ≫ chart)
    (D : Z.IdealSheafData) (hD : (D.support : Set Z) = (commonOpen q (fun _ => chart))ᶜ) :
    (D.support : Set Z) =
      {y | (∃ a, q (.inl (a,true)) y ∉ Proj.basicOpen (grade 1) (pivot 1 * other)) ∨
        ∃ b, q (.inr b) y ∉ Proj.basicOpen (grade 1) (pivot 1)} := by
  have : IsDominant j := ⟨j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  rw [hD,interior j u (coordinate_units ι hι u hu) q hq]
  ext y
  simp only [Set.mem_compl_iff,Set.mem_ofPred_eq,not_and_or,not_forall]

end RPH.ProjectiveLine
