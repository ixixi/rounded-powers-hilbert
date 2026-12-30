module

public import RPH.RegularUniversal
public import RPH.RegularFinite

@[expose] public section


/-! Descent of rational membership under a change of complex constants. -/
noncomputable section
open IntermediateField MvPolynomial RPH.Constants
open scoped Classical
namespace RPH.RegularConstants
variable {s d : ℕ} {K F : Type} [Field K] [Field F]

theorem transfer_mem [Countable K] (ρ : K →+* F) (σ : K →+* ℂ)
    (Y : Fin d → Functions s K) {x : Functions s K}
    (hx : changeField s ρ x ∈ adjoin F (Set.range fun i => changeField s ρ (Y i))) :
    changeField s σ x ∈ adjoin ℂ (Set.range fun i => changeField s σ (Y i)) := by
  let _ := ρ.toAlgebra
  obtain ⟨p,q,h⟩ := (mem_adjoin_range_iff F _ _).mp hx
  let S := p.coeffs ∪ q.coeffs
  let B := adjoin K (S : Set F)
  let j := B.val.toRingHom
  let _ : Countable B := countable_coeff S
  have hs : (S : Set F) ⊆ Set.range j := fun y hy => ⟨⟨y,subset_adjoin _ _ hy⟩,rfl⟩
  obtain ⟨p',hp'⟩ := mem_range_map_iff_coeffs_subset.mpr (show (p.coeffs : Set F) ⊆
    Set.range j from fun _ h => hs (Finset.mem_union_left _ h))
  obtain ⟨q',hq'⟩ := mem_range_map_iff_coeffs_subset.mpr (show (q.coeffs : Set F) ⊆
    Set.range j from fun _ h => hs (Finset.mem_union_right _ h))
  obtain ⟨τ,hτ⟩ := GenericFields.extend (algebraMap K B) σ
  let Z i := changeField s (algebraMap K B) (Y i)
  have hz : changeField s (algebraMap K B) x = aeval Z p' / aeval Z q' := by
    apply (changeField s j).injective
    rw [map_div₀,change_eval,change_eval,hp',hq']
    simp only [Z,change_comp,show j.comp (algebraMap K B) = ρ from rfl]
    exact h
  have hz' := congrArg (changeField s τ) hz
  rw [map_div₀,change_eval,change_eval] at hz'
  simp only [Z,change_comp,show τ.comp (algebraMap K B) = σ from RingHom.ext hτ] at hz'
  exact (mem_adjoin_range_iff _ _ _).mpr ⟨_,_,hz'⟩

theorem complex_mem [Countable K] (σ : K →+* ℂ) (ι : ℂ →+* F)
    (Y : Fin d → Functions s K) {x : Functions s ℂ}
    (hx : changeField s ι x ∈ adjoin F (Set.range fun i => changeField s (ι.comp σ) (Y i))) :
    x ∈ adjoin ℂ (Set.range fun i => changeField s σ (Y i)) := by
  let _ := σ.toAlgebra
  obtain ⟨p,q,hq,hpq,_⟩ := Presentation.canonical x
  let S := p.coeffs ∪ q.coeffs
  let B := adjoin K (S : Set ℂ)
  let j := B.val.toRingHom
  let _ : Countable B := countable_coeff S
  have contains (u : Params s ℂ) (hu : u = p ∨ u = q) (m) : u.coeff m ∈ j.range := by
    by_cases he : u.coeff m = 0
    · rw [he]
      exact zero_mem _
    have hm := mem_coeffs_iff.mpr ⟨m,mem_support_iff.mpr he,rfl⟩
    refine ⟨⟨_,subset_adjoin _ _ ?_⟩,rfl⟩
    rcases hu with rfl|rfl
    · exact Finset.mem_union_left _ hm
    · exact Finset.mem_union_right _ hm
  obtain ⟨z,hz⟩ := Presentation.unmap_fraction j hq hpq
    (contains _ (Or.inl rfl)) (contains _ (Or.inr rfl))
  let Z i := changeField s (algebraMap K B) (Y i)
  have tr := transfer_mem (ι.comp j) j Z (x := z)
  rw [← change_comp,hz] at tr
  simp only [Z,change_comp,show (ι.comp j).comp (algebraMap K B) = ι.comp σ from rfl,
    show j.comp (algebraMap K B) = σ from rfl] at tr
  exact tr hx

end RPH.RegularConstants

