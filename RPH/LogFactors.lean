module

public import RPH.LogReduction
public import Mathlib.RingTheory.LocalProperties.IntegrallyClosed

@[expose] public section


/-! Apply factoriality of regular local rings to the exact crossing
condition of the logarithmic height theorem. -/
noncomputable section
open Module IsLocalRing AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
namespace RPH.LogForm

/-- Stacks Project, Tag 0AG0, restricted to rings already known to be domains. -/
def RegularFactorial : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [IsRegularLocalRing R], UniqueFactorizationMonoid R

variable {R ι : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    [Finite ι] (z : ι → R) (hm : maximalIdeal R = Ideal.span (Set.range z))
    (hd : ringKrullDim R = (Nat.card ι : WithBot ℕ∞))

include hm hd
omit [IsDomain R] in
theorem regular_of_parameters : IsRegularLocalRing R := by
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [hm,hd]
  exact_mod_cast (Submodule.spanFinrank_span_le_ncard_of_finite
    (R := R) (Set.finite_range z)).trans (Nat.card_le_card_of_surjective (Set.rangeFactorization z) Set.rangeFactorization_surjective)

omit [IsDomain R] in
theorem irreducible_parameter (i : ι) : Irreducible (z i) := by
  classical
  let _ := Fintype.ofFinite ι
  have := regular_of_parameters z hm hd
  let m := maximalIdeal R
  let k := ResidueField R
  have hz : ∀ j, z j ∈ m := fun j => hm.ge (Ideal.subset_span (Set.mem_range_self _))
  let x : ι → m := fun j => ⟨z j,hz j⟩
  have hs : Submodule.span R (Set.range x) = ⊤ := by
    apply Submodule.map_injective_of_injective (f := m.subtype) m.subtype_injective
    rw [Submodule.map_top,Submodule.range_subtype,Submodule.map_span,← Set.range_comp]
    exact hm.symm
  have htop : Submodule.span k (Set.range (m.toCotangent ∘ x)) = ⊤ := by
    rw [Set.range_comp,CotangentSpace.span_image_eq_top_iff]
    exact hs
  have hc : Fintype.card ι = finrank k (CotangentSpace R) := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast hd.symm.trans ((IsRegularLocalRing.iff_finrank_cotangentSpace R).mp
      inferInstance).symm
  let b := basisOfTopLeSpanOfCardEqFinrank (m.toCotangent ∘ x) htop.ge hc
  have hn : m.toCotangent (x i) ≠ 0 := by simpa [b] using b.ne_zero i
  refine ⟨mem_nonunits_iff.mp (hz i),?_⟩
  intro a b he
  by_contra! h
  apply hn
  rw [Ideal.toCotangent_eq_zero,pow_two]
  change z i ∈ _
  rw [he]
  exact Ideal.mul_mem_mul (mem_nonunits_iff.mpr h.1) (mem_nonunits_iff.mpr h.2)

theorem prime_parameter (h : RegularFactorial) (i : ι) : Prime (z i) := by
  have := regular_of_parameters z hm hd
  have := h R
  exact (irreducible_parameter z hm hd i).prime

omit hm hd in
theorem crossing_parameters (h : RegularFactorial) {I : Ideal R} (hc : Crossing I) :
    IsRegularLocalRing R ∧ ∃ (m : ℕ) (d : Fin m → R), (∀ i, Prime (d i)) ∧
      I = Ideal.span {∏ i, d i} := by
  obtain ⟨α,hα,x,_,hx,hd,m,j,_,hI⟩ := hc
  exact ⟨regular_of_parameters x hx hd,m,x ∘ j,fun i => prime_parameter x hx hd h _,hI⟩

end RPH.LogForm
