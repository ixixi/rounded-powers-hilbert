module

public import RPH.FreeClosureTorus
public import RPH.Above

@[expose] public section


/-! Recover descent to the coefficient field from invariance on complete
ordered sets of roots. Remaining independent coefficients are then removed. -/
noncomputable section
open scoped Classical
open Finset IntermediateField
namespace RPH.FreeClosure
open Coordinate Newton

variable {s d : ℕ} {I : Type} [Fintype I]

section
open MvPolynomial

theorem coordinate_prefix (hd : d ≤ s) :
    ClosedFibres.Closed (@coord s ∘ Fin.castLE hd) := by
  let v : Fin d → Params s ℂ := X ∘ Fin.castLE hd
  have hv : AlgebraicIndependent ℂ v :=
    (algebraicIndependent_X _ _).comp _ (Fin.castLE_injective hd)
  apply fraction_descent v hv _ _ rfl
  intro p hp
  have hp' : Over v (aeval (R := ℂ) X p) := by
    rw [aeval_X_left]
    exact hp
  obtain ⟨q,hq⟩ := prefix_descent (X : Fin s → Params s ℂ) (algebraicIndependent_X _ _) hd p hp'
  rw [aeval_X_left] at hq
  exact ⟨q,hq⟩

theorem field_prefix (x : Fin s → F s) (hx : AlgebraicIndependent ℂ x)
    (hd : d ≤ s) (z : F s) (hz : IsAlgebraic (adjoin ℂ (Set.range (x ∘ Fin.castLE hd))) z)
    (hm : z ∈ adjoin ℂ (Set.range x)) : z ∈ adjoin ℂ (Set.range (x ∘ Fin.castLE hd)) := by
  let f : F s →ₐ[ℂ] F s := IsFractionRing.liftAlgHom
    (algebraicIndependent_iff_injective_aeval.mp hx)
  let b := hx.reprField ⟨z,hm⟩
  have fb : f b = z := hx.lift_reprField ⟨z,hm⟩
  let v := @coord s ∘ Fin.castLE hd
  have hv : AlgebraicIndependent ℂ v := (coord_indep s).comp _ (Fin.castLE_injective hd)
  have he : f ∘ v = x ∘ Fin.castLE hd := by
    funext i
    change f (pol (X _)) = _
    unfold f pol
    rw [IsFractionRing.liftAlgHom_apply,IsFractionRing.lift_algebraMap]
    exact aeval_X _ _
  have hb : Over (f ∘ v) (f b) := by
    rw [he,fb]
    exact (over_iff (hx.comp _ (Fin.castLE_injective hd))).mpr (isAlgebraic_adjoin_iff.mp hz)
  have hm' := coordinate_prefix hd b
    (isAlgebraic_adjoin_iff.mpr ((over_iff hv).mp (over_of_map _ f.injective hb)))
  have h := Coordinate.map_mem f v hm'
  rwa [fb,he] at h
end

section
open Polynomial

theorem perm_of_prod {K : Type} [Field K] (x y : I → K)
    (h : ∏ i, (X+C (x i)) = ∏ i, (X+C (y i))) :
    ∃ π : Equiv.Perm I, ∀ i, x i = y (π i) := by
  suffices ∀ S : Finset I, (∀ k ∉ S, x k = y k) →
      (∏ i ∈ S, (X+C (x i)) = ∏ i ∈ S, (X+C (y i))) →
      ∃ π : Equiv.Perm I, ∀ i, x i = y (π i) from this univ (by simp) h
  intro S
  clear h
  induction S using Finset.induction_on generalizing y with
  | empty => exact fun hh _ => ⟨1,fun i => hh i (notMem_empty _)⟩
  | @insert k S hk ih =>
    intro hh he
    have h' := congrArg (eval (-x k)) he
    rw [eval_prod,eval_prod,prod_eq_zero (mem_insert_self k S) (by simp),eq_comm,
      prod_eq_zero_iff] at h'
    obtain ⟨j,hj,hj'⟩ := h'
    have hx : x k = y j := by simpa [neg_add_eq_zero] using hj'
    let τ := Equiv.swap k j
    have hs (a) (ha : a ∉ insert k S) : τ a = a :=
      Equiv.swap_apply_of_ne_of_ne (fun e => ha (e ▸ mem_insert_self k S))
        (fun e => ha (e ▸ hj))
    have hn : ∀ a ∉ S, x a = (y ∘ τ) a := by
      intro a ha
      by_cases h : a = k
      · simp [h,hx,τ]
      have h' : a ∉ insert k S := by simp [h,ha]
      rw [Function.comp_apply,hs _ h',hh _ h']
    have ht : ∏ i ∈ insert k S, (X+C (x i)) = ∏ i ∈ insert k S, (X+C ((y ∘ τ) i)) := by
      rw [he]
      exact (τ.prod_comp (insert k S) (fun i => X+C (y i)) (fun a h => Classical.byContradiction fun ha => h (hs a ha))).symm
    rw [prod_insert hk,prod_insert hk,hn _ hk] at ht
    obtain ⟨π,hπ⟩ := ih (y ∘ τ) hn (mul_left_cancel₀ (monic_X_add_C _).ne_zero ht)
    exact ⟨τ * π,hπ⟩

theorem alg_lift (T L : Type) [Field T] [Field L] [Algebra T L] [Algebra.IsAlgebraic T L] :
    Nonempty (L →ₐ[T] AlgebraicClosure T) := ⟨IsAlgClosed.lift⟩

theorem complete_orbit (w : I → F s) (hi : AlgebraicIndependent ℂ (topE s w))
    (hw : ∀ i : Fin (Fintype.card I), E w (i.val+1) ∈ Dominance.coeffs s w)
    (z : F s)
    (ho : ∀ (K : Type) [Field K] [Algebra ℂ K] (f g : F s →ₐ[ℂ] K)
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
    exact ho K (g.restrictScalars ℂ) (f.restrictScalars ℂ) π hπ
  obtain ⟨a,ha⟩ := hz
  have e : algebraMap T (F s) a = z := f.injective ((f.commutes a).trans ha)
  exact e ▸ a.property
end

end RPH.FreeClosure
