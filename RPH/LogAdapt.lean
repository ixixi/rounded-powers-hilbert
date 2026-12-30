module

public import RPH.LogChange
public import RPH.LogCotangent

@[expose] public section


/-! Construct adapted parameters from the codimension of the center and
the ramification of a local parameter in codimension one. -/
noncomputable section
open Module KaehlerDifferential IsLocalRing
namespace RPH.LogForm
variable {K A C ι : Type} [Field K] [CharZero K] [CommRing A] [CommRing C]
    [IsRegularLocalRing A] [IsDomain C] [IsDiscreteValuationRing C]
    [Algebra K A] [Algebra.FormallySmooth K A]
    [Algebra K C] [Algebra A C] [IsScalarTower K A C] [IsLocalHom (algebraMap A C)]
    [Fintype ι] [DecidableEq ι]

theorem adapted_parameters (x : ι → A) (bx : Basis ι A (KaehlerDifferential K A))
    (hx : ∀ i, bx i = D K A (x i)) (b : Basis ι C (KaehlerDifferential K C))
    (h : 1 ≤ ringKrullDim A)
    (hr : ringKrullDim A = 1 → ∀ u : A, maximalIdeal A = Ideal.span {u} →
      ∃ π ∈ maximalIdeal C, ∃ (w : C) (e : ℕ), 1 < e ∧ algebraMap A C u = w * π ^ e) :
    ∃ (v : ι → C) (M : Matrix ι ι C), IsUnit M.det ∧
      jacobian b v = M * jacobian b (algebraMap A C ∘ x) ∧
      ∃ π ∈ maximalIdeal C,
        (∃ (i : ι) (u : C) (e : ℕ), 1 < e ∧ v i = u * π ^ e) ∨
        (∃ i j, i ≠ j ∧ π ∣ v i ∧ π ∣ v j) := by
  let r := finrank (ResidueField A) (CotangentSpace A)
  have hd : (r : WithBot ℕ∞) = ringKrullDim A :=
    (IsRegularLocalRing.iff_finrank_cotangentSpace A).mp inferInstance
  have h1 : 1 ≤ r := by rw [← hd] at h; exact_mod_cast h
  obtain ⟨z,bz,j,hz,hm⟩ := extend_parameters bx
  obtain ⟨M,hM,he⟩ := change_of_parameters x z bx bz hx hz b
  refine ⟨_,M,hM,he,?_⟩
  let i₀ : Fin r := ⟨0,h1⟩
  rcases h1.eq_or_lt with hr'|hr'
  · have hall : Set.range (z ∘ j) = {z (j i₀)} := by
      ext a
      constructor
      · rintro ⟨i,rfl⟩
        have hi : i = i₀ := Fin.ext (by change i.val = 0; have : i.val < r := i.isLt; omega)
        rw [hi]
        rfl
      · rintro rfl
        exact ⟨i₀,rfl⟩
    rw [hall] at hm
    obtain ⟨π,hπ,w,e,he',hw⟩ := hr (by rw [← hd,← hr']; simp) _ hm
    exact ⟨π,hπ,Or.inl ⟨j i₀,w,e,he',hw⟩⟩
  · let i₁ : Fin r := ⟨1,hr'⟩
    have hij : j i₀ ≠ j i₁ := j.injective.ne (fun he' => zero_ne_one (congrArg Fin.val he'))
    obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible C
    have hπm : π ∈ maximalIdeal C := by rw [hπ.maximalIdeal_eq]; exact Ideal.subset_span rfl
    have hp (i : Fin r) : π ∣ algebraMap A C (z (j i)) := by
      rw [← Ideal.mem_span_singleton,← hπ.maximalIdeal_eq]
      apply map_nonunit (algebraMap A C)
      exact hm.ge (Ideal.subset_span ⟨i,rfl⟩)
    exact ⟨π,hπm,Or.inr ⟨j i₀,j i₁,hij,hp i₀,hp i₁⟩⟩

end RPH.LogForm
