module

public import RPH.ModelHeightGerm
public import RPH.ModelHeightResolve
public import Mathlib.AlgebraicGeometry.ValuativeCriterion

@[expose] public section


/-! Passage from the point over the ultrapower to an affine neighbourhood
by shrinking the given chart to one principal open. -/
noncomputable section
open Filter CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open scoped Classical
namespace RPH.ModelHeight.Bounded
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K R A : Type} [Field K] [CommRing R] [CommRing A]
    {X : Scheme.{0}}

theorem sp_comp {B : Type} [CommRing B] (f : R →+* A) (g : A →+* B) :
    spMap g ≫ spMap f = spMap (g.comp f) := by
  rw [spMap,spMap,← Spec.map_comp,← CommRingCat.ofHom_comp]

theorem sp_injective {f g : R →+* A} (h : spMap f = spMap g) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem lift_range (j : sp A ⟶ X) [IsOpenImmersion j] (i : sp R ⟶ X)
    (hi : Set.range i ⊆ Set.range j) :
    ∃ p : A →+* R, spMap p ≫ j = i := by
  obtain ⟨p,hp⟩ := Spec.map_surjective (IsOpenImmersion.lift j i hi)
  exact ⟨p.hom,(congrArg (· ≫ j) hp).trans (IsOpenImmersion.lift_fac j i hi)⟩

theorem near_point (i : sp R ⟶ X) (j : sp A ⟶ X) [IsOpenImmersion j]
    (q : R →+* K) (h : supp (spMap q ≫ i) ∈ Set.range j) :
    ∃ a : R, q a ≠ 0 ∧ ∃ p : A →+* Localization.Away a, spMap p ≫ j = restrictChart a ≫ i := by
  let U : Set (PrimeSpectrum R) := i ⁻¹' Set.range j
  have ho : IsOpen U := j.isOpenEmbedding.isOpen_range.preimage i.continuous
  obtain ⟨_,⟨a,rfl⟩,ha,hU⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp ho
    (supp (spMap q)) h
  have hn : q a ≠ 0 := by
    intro he
    exact (PrimeSpectrum.mem_basicOpen a _).mp ha
      (show q a ∈ IsLocalRing.maximalIdeal K from he ▸ Ideal.zero_mem _)
  refine ⟨a,hn,lift_range j _ ?_⟩
  rintro _ ⟨x,rfl⟩
  refine hU ((PrimeSpectrum.mem_basicOpen a (restrictChart a x)).mpr ?_)
  intro hx
  have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a
  exact (show PrimeSpectrum (Localization.Away a) from x).isPrime.ne_top
    (Ideal.eq_top_of_isUnit_mem _ hx hu)

theorem shrink_sequence (f : ℕ → R →+* K) (a : R) (ha : sequence f a ≠ 0) :
    ∃ g : ℕ → Localization.Away a →+* K,
      (∀ᶠ n in atInfinity, spMap (g n) ≫ restrictChart a = spMap (f n)) ∧
      spMap (sequence g) ≫ restrictChart a = spMap (sequence f) := by
  have he : ∀ᶠ n in atInfinity, f n a ≠ 0 :=
    ((hyperfilter ℕ).em (fun n => f n a = 0)).resolve_left (fun h => ha (Germ.coe_eq.mpr h))
  obtain ⟨k,hk⟩ := he.exists
  let t (n : ℕ) := if f n a ≠ 0 then n else k
  have ht (n) : IsUnit (f (t n) a) := by
    rw [isUnit_iff_ne_zero]
    unfold t
    split <;> assumption
  let g (n) : Localization.Away a →+* K := IsLocalization.Away.lift a (ht n)
  have h : ∀ᶠ n in atInfinity, (g n).comp (algebraMap R (Localization.Away a)) = f n := by
    filter_upwards [he] with n hn
    ext r
    exact (IsLocalization.Away.lift_eq a (ht n) r).trans (by simp only [t,ite_eq_left hn])
  refine ⟨g,?_,?_⟩
  · filter_upwards [h] with n hn
    rw [restrictChart,sp_comp,hn]
  rw [restrictChart,sp_comp]
  apply congrArg spMap
  ext r
  exact Germ.coe_eq.mpr (h.mono (fun _ hn => DFunLike.congr_fun hn r))

theorem affine_sequence (f : ℕ → R →+* K) (i : sp R ⟶ X)
    (j : sp A ⟶ X) [IsOpenImmersion j] (h : supp (spMap (sequence f) ≫ i) ∈ Set.range j) :
    ∃ g : ℕ → A →+* K, (∀ᶠ n in atInfinity, spMap (g n) ≫ j = spMap (f n) ≫ i) ∧
      spMap (sequence g) ≫ j = spMap (sequence f) ≫ i := by
  obtain ⟨a,ha,p,hp⟩ := near_point i j (sequence f) h
  obtain ⟨g,hg,hg'⟩ := shrink_sequence f a ha
  refine ⟨fun n => (g n).comp p,?_,?_⟩
  · filter_upwards [hg] with n hn
    rw [← sp_comp,Category.assoc,hp,← Category.assoc,hn]
  change spMap ((sequence g).comp p) ≫ j = _
  rw [← sp_comp,Category.assoc,hp,← Category.assoc,hg']

end RPH.ModelHeight.Bounded
