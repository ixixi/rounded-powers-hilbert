module

public import RPH.ModelPoints
public import Mathlib.AlgebraicGeometry.FunctionField

@[expose] public section


/-! The points on an affine open eventually avoid each proper closed
subset of the ambient integral scheme. Extension of the point field
does not change this assertion. -/
noncomputable section
open Filter AlgebraicGeometry CategoryTheory RPH.GenericGerms RPH.Parameters
open scoped Classical
namespace RPH.Model
variable {K A L : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
  {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]

theorem pull_closed (i : Spec (.of A) ⟶ X) [IsOpenImmersion i] (Z : Set X)
    (hc : IsClosed Z) (hn : Z ≠ Set.univ) :
    ∃ a : A, a ≠ 0 ∧ ∀ x : PrimeSpectrum A, i x ∈ Z → a ∈ x.asIdeal := by
  have hg : genericPoint X ∉ Z := by
    intro h
    have hcl : closure ({genericPoint X} : Set X) ⊆ Z :=
      closure_minimal (Set.singleton_subset_iff.mpr h) hc
    rw [genericPoint_spec X] at hcl
    exact hn (Set.univ_subset_iff.mp hcl)
  obtain ⟨I,hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal (R:=A) _).mp (hc.preimage i.continuous)
  have hi : I ≠ ⊥ := by
    intro he
    rw [he,PrimeSpectrum.zeroLocus_bot] at hI
    have hin : i (genericPoint (Spec (.of A))) ∈ Z :=
      show genericPoint (Spec (.of A)) ∈ i ⁻¹' Z from hI.symm ▸ Set.mem_univ _
    rw [genericPoint_eq_of_isOpenImmersion] at hin
    exact hg hin
  obtain ⟨a,ha,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
  refine ⟨a,hne,fun x hx => ?_⟩
  have h : x ∈ i ⁻¹' Z := hx
  rw [hI] at h
  exact (PrimeSpectrum.mem_zeroLocus _ _).mp h ha

def atPoint (i : Spec (.of A) ⟶ X) (x : A →ₐ[K] K) {F : Type} [Field F] (j : K →+* F) :
    Spec (.of F) ⟶ X := Spec.map (CommRingCat.ofHom (j.comp x.toRingHom)) ≫ i

omit [IsDomain A] [AlgebraicGeometry.IsIntegral X] in
theorem atPoint_over (i : Spec (.of A) ⟶ X) (x : A →ₐ[K] K) {F : Type} [Field F]
    (j : K →+* F) (π : X ⟶ Spec (.of K))
    (hi : i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K A))) :
    atPoint i x j ≫ π = Spec.map (CommRingCat.ofHom j) := by
  rw [atPoint,Category.assoc,hi,← Spec.map_comp,← CommRingCat.ofHom_comp]
  congr 2
  ext a
  exact congrArg j (x.commutes a)

theorem avoids (i : Spec (.of A) ⟶ X) [IsOpenImmersion i] (x : ℕ → A →ₐ[K] K)
    (hn : ∀ a : A, a ≠ 0 → ∀ᶠ n in atTop, x n a ≠ 0) {F : Type} [Field F]
    (j : K →+* F) (t : Spec (.of F)) (Z : Set X) (hZ : IsClosed Z) (hne : Z ≠ Set.univ) :
    ∀ᶠ n in atTop, atPoint i (x n) j t ∉ Z := by
  obtain ⟨a,ha,h⟩ := pull_closed i Z hZ hne
  filter_upwards [hn a ha] with n hn'
  intro ht
  have hm := h (PrimeSpectrum.comap (j.comp (x n).toRingHom) t) ht
  have hmem : j (x n a) ∈ (show PrimeSpectrum F from t).asIdeal := hm
  exact (show PrimeSpectrum F from t).isPrime.ne_top
    (Ideal.eq_top_of_isUnit_mem _ hmem (isUnit_iff_ne_zero.mpr ((_root_.map_ne_zero j).mpr hn')))

end RPH.Model
