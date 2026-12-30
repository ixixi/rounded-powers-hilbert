module

public import RPH.FreeClosureOrbit

@[expose] public section


/-! Descent on a Laurent chart by transitivity on the geometric root choices. -/
noncomputable section
open scoped Classical
open IntermediateField
namespace RPH.FreeClosure
open Coordinate Newton

variable {s d N : ℕ} {I : Type} [Fintype I]


section
open MvPolynomial
variable {R K : Type} [CommRing R] [IsIntegrallyClosed R] [Field K]
variable [Algebra ℂ R] [Algebra ℂ K] [Algebra R K] [IsScalarTower ℂ R K] [IsFractionRing R K]
variable {ι : Type}

theorem integral_descent (x : ι → R) (y : ι → K) (hy : AlgebraicIndependent ℂ y)
    (he : (algebraMap R K) ∘ x = y)
    (h : ∀ p : R, Over x p → algebraMap R K p ∈ adjoin ℂ (Set.range y))
    (z : K) (hz : IsAlgebraic (adjoin ℂ (Set.range y)) z) :
    z ∈ adjoin ℂ (Set.range y) := by
  let f := IsScalarTower.toAlgHom ℂ R K
  have hf : Function.Injective f := IsFractionRing.injective R K
  subst y
  have ha : Over (f ∘ x) z := (over_iff hy).mpr (isAlgebraic_adjoin_iff.mp hz)
  let := (aeval (R := ℂ) x).toAlgebra
  let := (aeval (R := ℂ) (f ∘ x)).toAlgebra
  let : IsScalarTower (MvPolynomial ι ℂ) R K :=
    .of_algebraMap_eq fun p => congrArg (fun g : MvPolynomial ι ℂ →ₐ[ℂ] K => g p)
      (mapped_eval f x).symm
  obtain ⟨a,ha₀,hi⟩ := IsAlgebraic.exists_integral_multiple ha
  obtain ⟨p,hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hi.tower_top (A := R))
  have ha' : Over (f ∘ x) (f p) := by
    change Over (f ∘ x) (algebraMap R K p)
    rw [hp]
    exact hi.isAlgebraic
  have h' := h p (over_of_map f hf ha')
  let T := adjoin ℂ (Set.range (f ∘ x))
  have hm : aeval (f ∘ x) a ∈ T := by
    have hle : Algebra.adjoin ℂ (Set.range (f ∘ x)) ≤ T.toSubalgebra :=
      Algebra.adjoin_le (IntermediateField.subset_adjoin _ _)
    apply hle
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨a,rfl⟩
  have hn : aeval (f ∘ x) a ≠ 0 := (map_ne_zero_iff _ hy).mpr ha₀
  rw [hp,Algebra.smul_def] at h'
  have h'' := T.div_mem h' hm
  change aeval (f ∘ x) a * z / aeval (f ∘ x) a ∈ T at h''
  rw [mul_div_cancel_left₀ _ hn] at h''
  exact h''

end

theorem torus_descent {R : Type} [CommRing R] [IsIntegrallyClosed R] [Algebra ℂ R]
    [Algebra R (F s)] [IsScalarTower ℂ R (F s)] [IsFractionRing R (F s)]
    (hd : d ≤ s) (v : I → R) (w : I → F s)
    (hv : (IsScalarTower.toAlgHom ℂ R (F s)) ∘ v = w)
    (hi : AlgebraicIndependent ℂ (topE s w))
    (hw : ∀ i : Fin (Fintype.card I), E w (i.val+1) ∈ Dominance.coeffs s w)
    (ho : ∀ p : R, Over (topE d v) p →
      ∀ (K : Type) [Field K] [Algebra ℂ K] (f g : R →ₐ[ℂ] K)
        (π : Equiv.Perm I), (∀ i, f (v i) = g (v (π i))) → f p = g p) :
    ClosedFibres.Closed (topE d w) := by
  let e := IsScalarTower.toAlgHom ℂ R (F s)
  have hx : AlgebraicIndependent ℂ (topE d w) :=
    hi.comp (Fin.castLE hd) (Fin.castLE_injective hd)
  have he : e ∘ topE d v = topE d w := by rw [topE_map,hv]
  refine fun z hz => integral_descent (topE d v) (topE d w) hx he ?_ z hz
  intro p hp
  have ha := over_map e hp
  rw [he] at ha
  refine field_prefix _ hi hd (e p) (isAlgebraic_adjoin_iff.mpr ((over_iff hx).mp ha)) ?_
  refine complete_orbit w hi hw (e p) ?_
  intro K _ _ f g π hπ
  refine ho p hp K (f.comp e) (g.comp e) π ?_
  intro i
  change f ((e ∘ v) i) = g ((e ∘ v) (π i))
  rw [hv]
  exact hπ i

end RPH.FreeClosure
