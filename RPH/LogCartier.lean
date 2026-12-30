module

public import RPH.LogPrincipal

@[expose] public section


/-! Passage from local equations differing by units to an effective
Cartier divisor in the sense used by the height theorem. -/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open scoped nonZeroDivisors
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {X : Scheme.{0}} [IsLocallyNoetherian X] [AlgebraicGeometry.IsIntegral X]
    [CompactSpace X]

omit [CompactSpace X] [AlgebraicGeometry.IsIntegral X] in
theorem glue_principal {ι : Type} [Finite ι] (U : ι → X.affineOpens) (s : ∀ i, Γ(X,(U i).1))
    (hu : ∀ y : X, ∃ i, y ∈ (U i).1) (hs : ∀ i, s i ∈ (Γ(X,(U i).1))⁰)
    (p : ∀ y : X, O y)
    (hp : ∀ i y (hy : y ∈ (U i).1), Ideal.span {X.presheaf.germ _ y hy (s i)} =
      Ideal.span {p y}) :
    ∃ D : X.IdealSheafData, IsEffectiveCartier D ∧ ∀ y, idealAt D y = Ideal.span {p y} := by
  choose Y f hf hr he using fun i => principal_kernel (U i) (s i)
  let D := ⨅ i, (f i).ker
  have hd (i) : D.ideal (U i) = Ideal.span {s i} := by
    unfold D
    rw [Scheme.IdealSheafData.ideal_iInf,iInf_apply]
    refine le_antisymm ((iInf_le _ i).trans (he i).le) (le_iInf fun j => ?_)
    have := hf j
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    refine kernel_of_stalks (f j) _ _ (s j) _ (hr j) (by rw [he]; exact Ideal.subset_span rfl) ?_
    intro z hz hz'
    rw [← Ideal.mem_span_singleton,hp,← hp i z hz']
    exact Ideal.subset_span rfl
  refine ⟨D,fun y => ?_,fun y => ?_⟩
  · obtain ⟨i,hi⟩ := hu y
    exact ⟨U i,hi,s i,hs i,hd i⟩
  · obtain ⟨i,hi⟩ := hu y
    rw [ideal_on_affine D _ hi,hd,Ideal.map_span,Set.image_singleton]
    exact hp i y hi

theorem effective_glue (p : ∀ y : X, O y)
    (h : ∀ y : X, ∃ U : X.affineOpens, y ∈ U.1 ∧ ∃ s : Γ(X,U.1),
      s ≠ 0 ∧ ∀ z (hz : z ∈ U.1),
        Ideal.span {X.presheaf.germ _ z hz s} = Ideal.span {p z}) :
    ∃ D : X.IdealSheafData, IsEffectiveCartier D ∧ ∀ y, idealAt D y = Ideal.span {p y} := by
  choose U hu s hs he using h
  let W := fun y : X => ((U y).1 : Set X)
  have hc : Set.univ ⊆ ⋃ y, W y := fun z _ => Set.mem_iUnion.mpr ⟨z,hu z⟩
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover W (fun y => (U y).1.isOpen) hc
  refine glue_principal (fun i : T => U i.val) (fun i : T => s i.val)
    ?_ ?_ p (fun i => he i.val)
  · intro y
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hT (Set.mem_univ y))
    obtain ⟨hi,h⟩ := Set.mem_iUnion.mp hi
    exact ⟨⟨i,hi⟩,h⟩
  · intro i
    have : Nonempty (U i.val).1 := ⟨⟨_,hu i.val⟩⟩
    exact mem_nonZeroDivisors_of_ne_zero (hs _)

end RPH.LogForm
