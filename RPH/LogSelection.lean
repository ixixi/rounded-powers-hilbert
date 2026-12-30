module

public import RPH.LogFibre

@[expose] public section


/-! A transcendence basis of the parameter field can be chosen regular
at a given point by using either chart of each generator. -/
noncomputable section
open Module
namespace RPH.LogForm
variable {K E Ω C α : Type} [Field K] [Field E] [Field Ω] [CommRing C] [Fintype α]
    [Algebra K E] [Algebra E Ω] (x : α → E)
    (hx : IntermediateField.adjoin K (Set.range x) = ⊤)

include hx
open scoped IntermediateField.algebraAdjoinAdjoin in
omit [Algebra E Ω] in
theorem regular_selection {S : Set E} (h : ∀ i, x i ∈ S ∨ (x i)⁻¹ ∈ S) :
    ∃ (n : ℕ) (b : Fin n → E), IsTranscendenceBasis K b ∧ ∀ i, b i ∈ S := by
  classical
  let v := fun i => if x i ∈ S then x i else (x i)⁻¹
  have hv : ∀ i, v i ∈ S := by
    intro i
    unfold v
    split_ifs with hi
    · exact hi
    · exact (h i).resolve_left hi
  have he : IntermediateField.adjoin K (Set.range v) = ⊤ := by
    apply top_unique
    rw [← hx]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    have hi := IntermediateField.subset_adjoin K (Set.range v) (Set.mem_range_self i)
    unfold v at hi
    split_ifs at hi
    · exact hi
    · simpa using inv_mem hi
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range v)) E := by
    rw [he]
    exact ⟨fun x => isAlgebraic_algebraMap (⟨x,by simp⟩ : (⊤ : IntermediateField K E))⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range v)) E :=
    Algebra.IsAlgebraic.trans _ (IntermediateField.adjoin K (Set.range v)) E
  obtain ⟨T,hT,ht⟩ := exists_isTranscendenceBasis_subset (R := K) (Set.range v)
  have := ((Set.finite_range v).subset hT).fintype
  let e := (Fintype.equivFin T).symm
  refine ⟨_,_,ht.comp_equiv e,fun i => ?_⟩
  obtain ⟨j,hj⟩ := hT (e i).property
  change ↑(e i) ∈ S
  exact hj ▸ hv j

theorem regular_lifts (g : C →+* Ω)
    (h : ∀ i, algebraMap E Ω (x i) ∈ g.range ∨ ∃ t : C, g t * algebraMap E Ω (x i) = 1) :
    ∃ (n : ℕ) (b : Fin n → E) (c : Fin n → C),
      IsTranscendenceBasis K b ∧ g ∘ c = algebraMap E Ω ∘ b := by
  have hs (i) : x i ∈ (algebraMap E Ω) ⁻¹' (↑g.range : Set Ω) ∨
      (x i)⁻¹ ∈ (algebraMap E Ω) ⁻¹' (↑g.range : Set Ω) := by
    rcases h i with h|⟨t,ht⟩
    · exact Or.inl h
    · exact Or.inr ⟨t,by rw [map_inv₀]; exact (inv_eq_of_mul_eq_one_left ht).symm⟩
  obtain ⟨n,b,hb,hc⟩ := regular_selection x hx hs
  choose c h using fun i => (show ∃ r, g r = algebraMap E Ω (b i) from hc i)
  exact ⟨n,b,c,hb,funext h⟩

end RPH.LogForm
