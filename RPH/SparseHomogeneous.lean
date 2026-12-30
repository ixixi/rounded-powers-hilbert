module

public import RPH.SparseTorus

@[expose] public section


/-! Recovering the unscaled family by taking the product coordinate to one. -/
noncomputable section
open scoped Classical
namespace RPH.Sparse
open FreeClosure

variable {I S T : Type} [CommRing S] [CommRing T] [IsDomain T] [Algebra ℂ S] [Algebra ℂ T]
variable {g : Option I → T} {x : I → T} {E : I → ℕ}

theorem scaled_algebraic (hz : g none ≠ 0) (he : ∀ j, g (some j) = g none ^ E j * x j)
    (s : Set T) (hs : g none ∈ s) (j : I) (hj : g (some j) ∈ s) :
    IsAlgebraic (Algebra.adjoin ℂ s) (x j) := by
  let U := Algebra.adjoin ℂ s
  apply IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero (E j) hz))
  · exact isAlgebraic_algebraMap (⟨_,U.pow_mem (Algebra.subset_adjoin hs) (E j)⟩ : U)
  rw [← he]
  exact isAlgebraic_algebraMap (⟨_,Algebra.subset_adjoin hj⟩ : U)

theorem scaled_independent (hg : AlgebraicIndependent ℂ g) (hz : g none ≠ 0)
    (he : ∀ j, g (some j) = g none ^ E j * x j) : AlgebraicIndependent ℂ x := by
  apply algebraicIndependent_of_finite_type' (algebraMap ℂ T).injective
  intro t _ _ j hj hh
  let u := ({some j} : Set (Option I))ᶜ
  have hs : g none ∈ g '' u := ⟨none,by simp [u],rfl⟩
  have ha : IsAlgebraic (Algebra.adjoin ℂ (g '' u)) (x j) := by
    apply IsAlgebraic.adjoin_of_forall_isAlgebraic _ hh
    rintro _ ⟨⟨k,hk,rfl⟩,_⟩
    have hkj : k ≠ j := fun e => hj (e ▸ hk)
    exact scaled_algebraic hz he _ hs k ⟨some k,by simp [u,hkj],rfl⟩
  have hz' : IsAlgebraic (Algebra.adjoin ℂ (g '' u)) (g none) :=
    isAlgebraic_algebraMap (⟨_,Algebra.subset_adjoin hs⟩ : Algebra.adjoin ℂ (g '' u))
  apply hg.transcendental_adjoin (s := u) (i := some j) (by simp [u])
  rw [he]
  exact (hz'.pow _).mul ha

/-- The maps need only compose to an injection on the slice. -/
theorem slice_descent (f : I → S) (E : I → ℕ) (φ : S →ₐ[ℂ] T) (ψ : T →ₐ[ℂ] S)
    (hi : Function.Injective (ψ.comp φ))
    (g : Option I → T) (hg : AlgebraicIndependent ℂ g)
    (hz : g none ≠ 0) (hψ : ψ (g none) = 1)
    (he : ∀ j, g (some j) = g none ^ E j * φ (f j))
    (hc : ∀ U : Subalgebra ℂ T, (∀ i, g i ∈ U) → (∀ z, g none * z = 1 → z ∈ U) →
      ∀ h : T, IsAlgebraic (Algebra.adjoin ℂ (Set.range g)) h → h ∈ U) :
    AlgebraicIndependent ℂ f ∧ ∀ h : S, Over f h → ∃ p : MvPolynomial I ℂ, MvPolynomial.aeval f p = h := by
  have hx : AlgebraicIndependent ℂ (φ ∘ f) := scaled_independent hg hz he
  refine ⟨AlgebraicIndependent.of_comp φ hx,?_⟩
  intro h hh
  have ha := (over_iff hx).mp (over_map φ hh)
  have hb : IsAlgebraic (Algebra.adjoin ℂ (Set.range g)) (φ h) := by
    apply IsAlgebraic.adjoin_of_forall_isAlgebraic _ ha
    rintro _ ⟨⟨j,rfl⟩,_⟩
    exact scaled_algebraic (x := φ ∘ f) hz he _ (Set.mem_range_self _) j (Set.mem_range_self _)
  let U := Algebra.adjoin ℂ (Set.range (ψ.comp φ ∘ f))
  have hU : ψ (φ h) ∈ U := by
    apply hc (Subalgebra.comap ψ U) _ _ _ hb
    · rintro (_|j)
      · exact (show ψ (g none) ∈ U by rw [hψ]; exact U.one_mem)
      change ψ (g (some j)) ∈ U
      rw [he,map_mul,map_pow,hψ,one_pow,one_mul]
      exact Algebra.subset_adjoin (Set.mem_range_self j)
    · intro z hz'
      have h := congrArg ψ hz'
      rw [map_mul,hψ,one_mul,map_one] at h
      change ψ z ∈ U
      rw [h]
      exact U.one_mem
  unfold U at hU
  rw [Algebra.adjoin_range_eq_range_aeval] at hU
  obtain ⟨p,hp⟩ := hU
  refine ⟨p,hi ?_⟩
  rw [← AlgHom.comp_apply,mapped_eval]
  exact hp

end RPH.Sparse
