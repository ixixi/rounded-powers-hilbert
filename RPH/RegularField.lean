module

public import RPH.RegularCoordinates
public import RPH.RegularAffine
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

@[expose] public section


/-! Change of constants for rational maps. Only the finitely many
coefficients of a proposed counterexample enter the descent. -/
noncomputable section
open scoped Classical
open MvPolynomial IntermediateField RPH.Constants
namespace RPH.RegularConstants

variable {s d : ℕ} {K L : Type} [Field K] [Field L] {ι : Type}

theorem countable_coeff [Countable K] [Algebra K L] (S : Finset L) :
    Countable (adjoin K (S : Set L)) := by
  let A := MvPolynomial S K
  let _ : Countable A := Function.Injective.countable
    (f := fun p : MvPolynomial S K => AddMonoidAlgebra.coeff p)
    (fun _ _ h => MvPolynomial.ext _ _ (fun i => DFunLike.congr_fun h i))
  let F : A × A → L := fun p => aeval ((↑) : S → L) p.1 / aeval ((↑) : S → L) p.2
  have h : (S : Set L) = Set.range ((↑) : S → L) := by ext; simp
  have sub : (adjoin K (S : Set L) : Set L) ⊆ Set.range F := by
    intro x hx
    rw [h] at hx
    obtain ⟨p,q,hpq⟩ := (mem_adjoin_range_iff K _ x).mp hx
    exact ⟨(p,q),hpq.symm⟩
  exact ((Set.countable_range F).mono sub).to_subtype

theorem change_eval (φ : K →+* L) (Y : ι → Functions s K)
    (p : MvPolynomial ι K) :
    changeField s φ (aeval Y p) =
      aeval (fun i => changeField s φ (Y i)) (MvPolynomial.map φ p) := by
  have h : (changeField s φ).comp (aeval Y : MvPolynomial ι K →ₐ[K] _).toRingHom =
      (aeval (fun i => changeField s φ (Y i)) : MvPolynomial ι L →ₐ[L] _).toRingHom.comp
        (MvPolynomial.map φ) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [change_scalar]
    · intro i
      simp
  exact DFunLike.congr_fun h p

theorem independent_up [Countable K] (ρ : K →+* L) (σ : K →+* ℂ) (Y : ι → Functions s K)
    (hi : AlgebraicIndependent ℂ (fun i => changeField s σ (Y i))) :
    AlgebraicIndependent L (fun i => changeField s ρ (Y i)) := by
  let _ := ρ.toAlgebra
  refine algebraicIndependent_iff.mpr fun p hp => ?_
  let B := adjoin K (p.coeffs : Set L)
  let j := B.val.toRingHom
  let _ : Countable B := countable_coeff p.coeffs
  obtain ⟨τ,hτ⟩ := GenericFields.extend (algebraMap K B) σ
  have h : (p.coeffs : Set L) ⊆ Set.range j :=
    fun x hx => ⟨⟨x,subset_adjoin _ _ hx⟩,rfl⟩
  obtain ⟨q,hq⟩ := mem_range_map_iff_coeffs_subset.mpr h
  let Z i := changeField s (algebraMap K B) (Y i)
  have hz : aeval Z q = 0 := by
    apply (changeField s j).injective
    rw [change_eval, hq, map_zero]
    have hj : j.comp (algebraMap K B) = ρ := rfl
    simp only [Z,change_comp,hj]
    exact hp
  have hz' := congrArg (changeField s τ) hz
  rw [change_eval, map_zero] at hz'
  have hj : τ.comp (algebraMap K B) = σ := RingHom.ext hτ
  simp only [Z,change_comp,hj] at hz'
  have : q = 0 := MvPolynomial.map_injective τ τ.injective
    ((algebraicIndependent_iff.mp hi _ hz').trans (map_zero _).symm)
  rw [← hq,this,map_zero]

theorem regular_up [Countable K] (ρ : K →+* L) (σ : K →+* ℂ) (Y : Fin d → Functions s K)
    (h : RegularMap (fun i => changeField s σ (Y i))) :
    let W i := changeField s ρ (Y i)
    AlgebraicIndependent L W ∧
    ∀ x : Functions s L, IsAlgebraic (adjoin L (Set.range W)) x → x ∈ adjoin L (Set.range W) := by
  intro W
  let _ := ρ.toAlgebra
  have hw := independent_up ρ σ Y h.1
  refine ⟨hw,fun x hx => ?_⟩
  obtain ⟨p,q,hq,hpq,_⟩ := Presentation.canonical x
  let S := p.coeffs ∪ q.coeffs
  let B := adjoin K (S : Set L)
  let j := B.val.toRingHom
  let _ : Countable B := countable_coeff S
  have contains (u : Params s L) (hu : u = p ∨ u = q) (m) : u.coeff m ∈ j.range := by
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
  obtain ⟨τ,hτ⟩ := GenericFields.extend (algebraMap K B) σ
  let Z i := changeField s (algebraMap K B) (Y i)
  have zσ : (fun i => changeField s τ (Z i)) = (fun i => changeField s σ (Y i)) := by
    simp only [Z,change_comp,show τ.comp (algebraMap K B) = σ from RingHom.ext hτ]
  have zρ : (fun i => changeField s j (Z i)) = W := by
    simp only [Z,change_comp,show j.comp (algebraMap K B) = ρ from rfl,W]
  suffices changeField s τ z ∈ adjoin ℂ (Set.range fun i => changeField s τ (Z i)) by
    have hi : AlgebraicIndependent ℂ (fun i => changeField s τ (Z i)) := zσ.symm ▸ h.1
    let _ : CharZero B := ⟨fun a b hab => by simpa using congrArg τ hab⟩
    simpa only [hz,zρ] using change_adjoin j Z (descend_mem τ hi this)
  rw [zσ]
  apply h.2
  by_contra ht
  have hi := (h.1.option_iff_transcendental (changeField s τ z)).mpr
    (IntermediateField.transcendental_adjoin_iff.mp ht)
  let Z' (i : Option (Fin d)) := i.elim z Z
  have opt (F : Type) [Field F] (κ : B →+* F) :
      (fun i => changeField s κ (Z' i)) =
        fun i : Option (Fin d) => i.elim (changeField s κ z) (fun a => changeField s κ (Z a)) := by
    funext i
    cases i <;> rfl
  have hx' := independent_up j τ Z' (by rw [opt,zσ]; exact hi)
  rw [opt,zρ,hz] at hx'
  exact IntermediateField.transcendental_adjoin_iff.mpr
    ((hw.option_iff_transcendental x).mp hx') hx

end RPH.RegularConstants
