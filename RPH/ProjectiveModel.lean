module

public import RPH.ProjectiveRegular
public import RPH.ModelHeightCover

@[expose] public section


/-! The common boundary on the covering model. The original affine
coordinates and all their translated systems have the same interior,
so the same reduced boundary works at every place. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open RPH.ModelHeight RPH.Laurent RPH.GenericLaurent RPH.Projection
namespace RPH.ProjectiveLine
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] MvPolynomial.gradedAlgebra chart_open
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral Cover.op

theorem transfer {I A R : Type} [Finite I] [CommRing A] [CommRing R] [Algebra A R]
    {Y : Scheme.{0}} [IsReduced Y] (i : affine R ⟶ Y) [IsDominant i]
    (π : Y ⟶ affine A) (hi : i ≫ π = pull (algebraMap A R))
    (q w : I → (Y ⟶ line)) (u t : I → R)
    (hq : ∀ b, i ≫ q b = atValue (u b) ≫ chart)
    (hw : ∀ b, i ≫ w b = atValue (t b) ≫ chart)
    (ht : ∀ C : Subring R, (∀ x, algebraMap A R x ∈ C) → (∀ b, u b ∈ C) → ∀ b, t b ∈ C) :
    commonOpen q (fun _ => chart) ⊆ commonOpen w (fun _ => chart) := by
  let U : Y.Opens := ⟨_,open_common q (fun _ => chart)⟩
  have hu : Set.range i ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y,rfl⟩ b
    change (i ≫ q b) y ∈ Set.range chart
    rw [hq]
    exact ⟨atValue (u b) y,rfl⟩
  let j := IsOpenImmersion.lift U.ι i hu
  have hj : j ≫ U.ι = i := IsOpenImmersion.lift_fac _ _ _
  have : IsDominant (j ≫ U.ι) := by rw [hj]; infer_instance
  have := IsDominant.of_comp_of_isOpenImmersion j U.ι
  have hc := in_range j (U.ι ≫ π) (algebraMap A R) (by rw [← Category.assoc,hj,hi])
  have ha (b) : u b ∈ (restrict j).range := by
    apply (regular j (U.ι ≫ q b) (u b) (by rw [← Category.assoc,hj,hq])).mp
    exact fun z => z.property b
  intro y hy b
  exact (regular j (U.ι ≫ w b) (t b) (by rw [← Category.assoc,hj,hw])).mpr
    (ht _ hc ha b) ⟨y,hy⟩

variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω}
    (V : Cover f P ρ η) (v : RPH.Place K)

def values : Index f.s l → V.R :=
  Sum.elim (fun j => V.u (.inl j)) (translated f P V.u V.tor v)

def system (w : Fin l → (V.X ⟶ line)) : Index f.s l → (V.X ⟶ line) :=
  Sum.elim (fun j => V.q (.inl j)) w

theorem regular_shift (C : Subring V.R) (hc : ∀ x, algebraMap K V.R x ∈ C)
    (hu : ∀ j, V.u (.inl j) ∈ C) (j : Fin l) :
    V.u (.inr j) - translated f P V.u V.tor v j ∈ C := by
  rw [translated,sub_sub_cancel]
  apply C.sum_mem
  intro b hb
  exact C.mul_mem (laurent_mem V.ι V.inj V.u V.hu C hu _ b (V.ht b hb)) (hc _)

theorem same_interior (w : Fin l → (V.X ⟶ line))
    (hw : ∀ j, V.i ≫ w j = atValue (translated f P V.u V.tor v j) ≫ chart) :
    commonOpen V.q (fun _ => chart) = commonOpen (system V w) (fun _ => chart) := by
  have : IsDominant V.i := ⟨V.i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have he (b) : V.i ≫ system V w b = atValue (values V v b) ≫ chart := by
    cases b with
    | inl j => exact V.hq _
    | inr j => exact hw j
  apply Set.Subset.antisymm
  · apply transfer V.i V.π V.hi V.q _ V.u (values V v) V.hq he
    rintro C hc hu (j|j)
    · exact hu _
    · have h := C.sub_mem (hu (.inr j)) (regular_shift V v C hc (fun i => hu (.inl i)) j)
      rw [sub_sub_cancel] at h
      exact h
  · apply transfer V.i V.π V.hi _ V.q (values V v) V.u he V.hq
    rintro C hc hu (j|j)
    · exact hu (.inl j)
    · have h := C.add_mem (regular_shift V v C hc (fun i => hu (.inl i)) j) (hu (.inr j))
      change V.u (.inr j) - translated f P V.u V.tor v j + translated f P V.u V.tor v j ∈ C at h
      rwa [sub_add_cancel] at h

theorem base_boundary :
    (V.D.support : Set V.X) =
      {y | (∃ a, V.q (.inl (a,true)) y ∉ Proj.basicOpen (grade 1) (pivot 1 * other)) ∨
        ∃ b, V.q (.inr b) y ∉ Proj.basicOpen (grade 1) (pivot 1)} :=
  support V.i V.ι V.inj V.u V.hu V.q V.hq V.D V.boundary

theorem common_boundary :
    ∃ w : Fin l → (V.X ⟶ line),
      (∀ j, V.i ≫ w j = atValue (translated f P V.u V.tor v j) ≫ chart) ∧
      (V.D.support : Set V.X) =
        {y | (∃ a, V.q (.inl (a,true)) y ∉ Proj.basicOpen (grade 1) (pivot 1 * other)) ∨
          ∃ b, w b y ∉ Proj.basicOpen (grade 1) (pivot 1)} := by
  choose w hw using V.extra v
  refine ⟨w,hw,?_⟩
  have : IsDominant V.i := ⟨V.i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have hu (a : Fin f.s) : values V v (.inl (a,true)) * values V v (.inl (a,false)) = 1 :=
    coordinate_units V.ι V.inj V.u V.hu a
  have he (b) : V.i ≫ system V w b = atValue (values V v b) ≫ chart := by
    cases b with
    | inl j => exact V.hq _
    | inr j => exact hw j
  rw [V.boundary,same_interior V v w hw, interior V.i _ hu (system V w) he]
  ext y
  simp only [Set.mem_compl_iff,Set.mem_ofPred_eq,not_and_or,not_forall]
  rfl

end RPH.ProjectiveLine
