module

public import RPH.FreeClosureAll

@[expose] public section


/-! Keep the first integral multiple throughout descent, all the way to
the polynomial ring in the specified initial coefficients. -/
noncomputable section
open scoped Classical
open MvPolynomial IntermediateField
namespace RPH.FreeClosure
open Coordinate Newton

variable {s d N : ℕ}

def IntegralOver (x : Fin d → F s) (P : F s) : Prop :=
  letI := (aeval (R := ℂ) x).toAlgebra
  IsIntegral (Params d ℂ) P

theorem integral_prefix (x : Fin s → F s) (hx : AlgebraicIndependent ℂ x)
    (hd : d ≤ s) (P : F s) (hi : IntegralOver (x ∘ Fin.castLE hd) P)
    (hm : P ∈ adjoin ℂ (Set.range x)) :
    (∃ p : Params s ℂ, aeval x p = P) ∧
    (∃ q : Params d ℂ, aeval (x ∘ Fin.castLE hd) q = P) := by
  let f : F s →ₐ[ℂ] F s := IsFractionRing.liftAlgHom
    (algebraicIndependent_iff_injective_aeval.mp hx)
  let b := hx.reprField ⟨P,hm⟩
  have fb : f b = P := hx.lift_reprField ⟨P,hm⟩
  have fe (p : Params s ℂ) : f (pol p) = aeval x p := by
    unfold f pol
    rw [IsFractionRing.liftAlgHom_apply,IsFractionRing.lift_algebraMap]
    rfl
  let y := x ∘ Fin.castLE hd
  let := (aeval (R := ℂ) y).toAlgebra
  have hP : IsIntegral (Params d ℂ) P := hi
  have hb : IsIntegral (Params s ℂ) b := by
    obtain ⟨g,hg,hg'⟩ := hP
    let r := (rename (Fin.castLE hd) : Params d ℂ →ₐ[ℂ] Params s ℂ).toRingHom
    have hr : (f.toRingHom.comp (algebraMap (Params s ℂ) (F s))).comp r =
        algebraMap (Params d ℂ) (F s) := by
      apply RingHom.ext
      intro p
      change f (pol (rename (Fin.castLE hd) p)) = aeval y p
      rw [fe,aeval_rename]
    refine ⟨g.map r,hg.map r,?_⟩
    apply f.injective
    change f.toRingHom _ = f.toRingHom _
    rw [map_zero,Polynomial.hom_eval₂,Polynomial.eval₂_map,hr]
    change Polynomial.eval₂ _ (f b) _ = _
    rwa [fb]
  obtain ⟨p,hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp hb
  have hp' : aeval x p = P := (fe p).symm.trans ((congrArg f hp).trans fb)
  have hq : Over y (aeval x p) := by rw [hp']; exact hP.isAlgebraic
  obtain ⟨q,eq⟩ := prefix_descent x hx hd p hq
  exact ⟨⟨p,hp'⟩,q,eq.trans hp'⟩

def RingDescent (x : Fin s → F s) (hd : d ≤ s) : Prop :=
  ∀ P : F s, IntegralOver (x ∘ Fin.castLE hd) P →
    (∃ p : Params s ℂ, aeval x p = P) ∧
    (∃ q : Params d ℂ, aeval (x ∘ Fin.castLE hd) q = P)

theorem same_multiple (x : Fin s → F s) (hx : AlgebraicIndependent ℂ x)
    (hd : d ≤ s) (h : RingDescent x hd) (z : F s)
    (hz : IsAlgebraic (adjoin ℂ (Set.range (x ∘ Fin.castLE hd))) z) :
    ∃ a : Params d ℂ, a ≠ 0 ∧
      let P := aeval (x ∘ Fin.castLE hd) a * z
      IntegralOver (x ∘ Fin.castLE hd) P ∧
      (∃ p : Params s ℂ, aeval x p = P) ∧
      (∃ q : Params d ℂ, aeval (x ∘ Fin.castLE hd) q = P) := by
  let y := x ∘ Fin.castLE hd
  let := (aeval (R := ℂ) y).toAlgebra
  have ha : IsAlgebraic (Params d ℂ) z :=
    (over_iff (hx.comp _ (Fin.castLE_injective hd))).mpr (isAlgebraic_adjoin_iff.mp hz)
  obtain ⟨a,ha,hi⟩ := IsAlgebraic.exists_integral_multiple ha
  rw [Algebra.smul_def] at hi
  exact ⟨a,ha,hi,h _ hi⟩

variable {I : Type} [Fintype I]

theorem ring_descent (hd : d ≤ s) (v : I → A s) (w : I → F s)
    (hv : emb s ∘ v = w)
    (hi : AlgebraicIndependent ℂ (topE s w))
    (hw : ∀ i : Fin (Fintype.card I), E w (i.val+1) ∈ Dominance.coeffs s w)
    (ho : ∀ p : A s, Over (topE d v) p →
      ∀ (K : Type) [Field K] [Algebra ℂ K] (f g : A s →ₐ[ℂ] K)
        (π : Equiv.Perm I), (∀ i, f (v i) = g (v (π i))) → f p = g p) :
    RingDescent (topE s w) hd := by
  intro P hP
  apply integral_prefix _ hi hd _ hP
  have := normal s
  have he : emb s ∘ topE d v = topE d w := by rw [topE_map,hv]
  let := (aeval (R := ℂ) (topE d v)).toAlgebra
  let := (aeval (R := ℂ) (topE d w)).toAlgebra
  let : IsScalarTower (Params d ℂ) (A s) (F s) :=
    .of_algebraMap_eq fun p => congrArg (fun g : Params d ℂ →ₐ[ℂ] F s => g p)
      ((mapped_eval (emb s) (topE d v)).trans (congrArg _ he)).symm
  have h : IsIntegral (Params d ℂ) P := hP
  obtain ⟨p,hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp (h.tower_top (A := A s))
  change emb s p = P at hp
  have ha : Over (emb s ∘ topE d v) (emb s p) := by rw [he,hp]; exact h.isAlgebraic
  rw [← hp]
  refine complete_orbit w hi hw (emb s p) ?_
  intro K _ _ f g π hπ
  refine ho p (over_of_map _ (emb_inj s) ha) K (f.comp (emb s)) (g.comp (emb s)) π ?_
  intro i
  change f ((emb s ∘ v) i) = g ((emb s ∘ v) (π i))
  rw [hv]
  exact hπ i

end RPH.FreeClosure
