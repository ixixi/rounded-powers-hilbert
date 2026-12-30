module

public import RPH.JointPoint

@[expose] public section

/-! Restrict permutations in a root model to the original algebraic closure. -/
noncomputable section
open Polynomial Equiv RPH.Groups
open scoped Classical
namespace RPH.Joint

variable {K L I : Type} [Field K] [Field L] {d : ℕ}

theorem transport_swap [IsAlgClosed L] (j : K →+* L)
    (P : K[X]) (Q : I → K[X]) (a : Fin d → L)
    (he : P.map j = ∏ i, (X-C (a i)))
    (ha : ∀ i l, i ≠ l → ∃ σ : L ≃+* L, (∀ v, σ (j v) = j v) ∧
      (∀ t, σ (a t) = a (swap i l t)) ∧
      ∀ b z, (Q b).eval₂ j z = 0 → σ z = z)
    (x y : RootSpace P) (hxy : x ≠ y) :
    ∃ σ : Absolute K, rootAction P σ = swap x y ∧ ∀ b, rootAction (Q b) σ = 1 := by
  let : Algebra K L := j.toAlgebra
  let u : AlgebraicClosure K →ₐ[K] L := IsAlgClosed.lift
  have hm (z : RootSpace P) : ∃ i, u z.val = a i := by
    have h : (P.map j).eval (u z.val) = 0 :=
      (eval_map_algebraMap (B := L) _ _).trans
        (aeval_eq_zero_of_mem_rootSet (rootSet_mapsTo u z.property))
    rw [he,eval_prod,Finset.prod_eq_zero_iff] at h
    obtain ⟨i,_,hi⟩ := h
    exact ⟨i,by simpa [sub_eq_zero] using hi⟩
  choose f hf using hm
  have hi : Function.Injective f := fun z w e => Subtype.ext
    (u.injective ((hf z).trans ((congrArg a e).trans (hf w).symm)))
  obtain ⟨σ,hσ,hg,hq⟩ := ha (f x) (f y) (hi.ne hxy)
  let : Algebra (AlgebraicClosure K) L := u.toRingHom.toAlgebra
  let : IsScalarTower K (AlgebraicClosure K) L :=
    IsScalarTower.of_algebraMap_eq (fun v => (u.commutes v).symm)
  let τ : L ≃ₐ[K] L := AlgEquiv.ofRingEquiv (f := σ) hσ
  let γ : Absolute K := τ.restrictNormal (AlgebraicClosure K)
  have hγ (z) : u (γ z) = σ (u z) := τ.restrictNormal_commutes _ z
  refine ⟨γ,?_,?_⟩
  · ext z
    apply u.injective
    change u (γ z.val) = u (swap x y z).val
    rw [hγ,hf,hg,hf]
    simp only [swap_apply_def,hi.eq_iff]
    split_ifs <;> rfl
  · intro b
    ext z
    apply u.injective
    change u (γ z.val) = u z.val
    rw [hγ]
    exact hq b _ (aeval_eq_zero_of_mem_rootSet (rootSet_mapsTo u z.property))

variable {R : Type} [CommRing R]

theorem fraction_swap [Algebra R K] [IsFractionRing R K]
    (M : R →+* R) (hM : Function.Injective M)
    (P : R[X]) (Q : I → R[X]) (r : Fin d → R)
    (he : P.map M = ∏ i, (X+C (r i)))
    (hs : ∀ t, (((Q t).map M).map (algebraMap R K)).Separable)
    (ha : ∀ i l, i ≠ l → ∃ σ : AlgebraicClosure K ≃+* AlgebraicClosure K,
      (∀ v, σ (algebraMap R (AlgebraicClosure K) (M v)) = algebraMap R _ (M v)) ∧
      (∀ t, σ (algebraMap R (AlgebraicClosure K) (r t)) = algebraMap R _ (r (swap i l t))) ∧
      ∀ b, ∀ z : RootSpace (((Q b).map M).map (algebraMap R K)), σ z.val = z.val)
    (x y : RootSpace (P.map (algebraMap R K))) (hxy : x ≠ y) :
    ∃ σ : Absolute K, rootAction (P.map (algebraMap R K)) σ = swap x y ∧
      ∀ t, rootAction ((Q t).map (algebraMap R K)) σ = 1 := by
  let A := AlgebraicClosure K
  let ι := algebraMap R A
  have hi : Function.Injective ι := by
    rw [show ι = _ from IsScalarTower.algebraMap_eq R K A]
    exact (algebraMap K A).injective.comp (IsFractionRing.injective R K)
  have hj : Function.Injective (ι.comp M) := hi.comp hM
  obtain ⟨j,ej⟩ : ∃ j : K →+* A, j.comp (algebraMap R K) = ι.comp M := by
    refine ⟨IsFractionRing.lift (K := K) hj,?_⟩
    apply RingHom.ext
    intro a
    rw [RingHom.comp_apply,IsFractionRing.lift_algebraMap]
  refine transport_swap j _ (fun t => (Q t).map (algebraMap R K))
    (fun i => -ι (r i)) ?_ ?_ x y hxy
  · rw [map_map,ej,← map_map,he,Polynomial.map_prod]
    simp
  · intro i l hil
    obtain ⟨σ,hσ,hr,hp⟩ := ha i l hil
    refine ⟨σ,?_,?_,?_⟩
    · have e : σ.toRingHom.comp j = j := by
        apply IsFractionRing.ringHom_ext (A := R)
        intro a
        change σ (j (algebraMap R K a)) = j (algebraMap R K a)
        rw [show j (algebraMap R K a) = ι (M a) from DFunLike.congr_fun ej a]
        exact hσ a
      exact fun v => DFunLike.congr_fun e v
    · intro t
      rw [map_neg]
      exact congrArg Neg.neg (hr t)
    · intro t z hz
      have he' : aeval z (((Q t).map M).map (algebraMap R K)) = 0 := by
        rw [aeval_map_algebraMap,aeval_def,eval₂_map]
        rw [eval₂_map,ej] at hz
        exact hz
      exact hp t ⟨z, mem_rootSet.mpr ⟨(hs t).ne_zero,he'⟩⟩

end RPH.Joint
