module

public import RPH.OrderedComplex

@[expose] public section


/-! To prove relative algebraic closedness by paths it suffices to
compare two embeddings of the Laurent chart at a generic point. -/
noncomputable section
open scoped Classical
open Finset IntermediateField Polynomial
namespace RPH.Ordered
open Coordinate Newton FreeClosure
variable {s d : ℕ} {I : Type} [Fintype I]

theorem generic_orbit (w : I → F s) (hi : AlgebraicIndependent ℂ (topE s w))
    (hw : ∀ i : Fin (Fintype.card I), E w (i.val+1) ∈ Dominance.coeffs s w)
    (z : F s)
    (ho : ∀ (K : Type) [Field K] [Algebra ℂ K] (_ : K ≃+* ℂ) (f g : F s →ₐ[ℂ] K)
      (π : Equiv.Perm I), (∀ i, f (w i) = g (w (π i))) → f z = g z) :
    z ∈ Dominance.coeffs s w := by
  let T := Dominance.coeffs s w
  have ht : Algebra.IsAlgebraic T (F s) :=
    (hi.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [trdeg_functions,Cardinal.mk_fin])).isAlgebraic_field
  let K := AlgebraicClosure T
  obtain ⟨f⟩ := alg_lift T (F s)
  have hz : f z ∈ Set.range (algebraMap T K) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    let g := σ.toAlgHom.comp f
    let P : Polynomial T := Groups.monicFamily
      (fun i : Fin (Fintype.card I) => (⟨E w (i.val+1),hw i⟩ : T))
    have hp (j : F s →ₐ[T] K) :
        P.map (algebraMap T K) = ∏ i, (X+C (j (w i))) := by
      have he : P.map (algebraMap T (F s)) = ∏ i, (X+C (w i)) := by
        unfold P
        rw [Groups.monic_map]
        exact Dominance.vieta w
      have h := congrArg (Polynomial.map j.toRingHom) he
      have eq : j.toRingHom.comp (algebraMap T (F s)) = algebraMap T K :=
        RingHom.ext j.commutes
      rw [Polynomial.map_map,eq,Polynomial.map_prod] at h
      simpa using h
    obtain ⟨π,hπ⟩ := perm_of_prod (g ∘ w) (f ∘ w) ((hp g).symm.trans (hp f))
    exact ho K (Classical.choice (over_complex T)) (g.restrictScalars ℂ) (f.restrictScalars ℂ) π hπ
  obtain ⟨a,ha⟩ := hz
  have e : algebraMap T (F s) a = z := f.injective ((f.commutes a).trans ha)
  exact e ▸ a.property

theorem generic_descent {R : Type} [CommRing R] [IsIntegrallyClosed R] [Algebra ℂ R]
    [Algebra R (F s)] [IsScalarTower ℂ R (F s)] [IsFractionRing R (F s)]
    (hd : d ≤ s) (v : I → R) (w : I → F s)
    (hv : (IsScalarTower.toAlgHom ℂ R (F s)) ∘ v = w)
    (hi : AlgebraicIndependent ℂ (topE s w))
    (hw : ∀ i : Fin (Fintype.card I), E w (i.val+1) ∈ Dominance.coeffs s w)
    (ho : ∀ p : R, Over (topE d v) p →
      ∀ (K : Type) [Field K] [Algebra ℂ K] (_ : K ≃+* ℂ) (f g : F s →ₐ[ℂ] K)
        (π : Equiv.Perm I), (∀ i, f (w i) = g (w (π i))) →
          f (algebraMap R (F s) p) = g (algebraMap R (F s) p)) :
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
  refine generic_orbit w hi hw (e p) ?_
  exact ho p hp

end RPH.Ordered
