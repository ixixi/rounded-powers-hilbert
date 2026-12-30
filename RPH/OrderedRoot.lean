module

public import RPH.KummerChart
public import RPH.RegularEtale

@[expose] public section


/-! A monic separable polynomial defines a finite étale algebra even over
an arbitrary coefficient ring. -/
noncomputable section
open Polynomial
namespace RPH.Ordered
variable {R : Type} [CommRing R] {p : R[X]}

theorem root_etale (hm : p.Monic) (hs : p.Separable) : Algebra.Etale R (AdjoinRoot p) := by
  obtain ⟨a,b,e⟩ := hs
  let P : StandardEtalePair R := ⟨p,hm,1,b,a,1,by rw [one_pow,mul_comm _ b,mul_comm p,add_comm,e]⟩
  let f : P.Ring →ₐ[R] AdjoinRoot p := P.lift (AdjoinRoot.root p)
    ⟨AdjoinRoot.eval₂_root p, by change IsUnit (aeval (AdjoinRoot.root p) (1 : R[X])); simp⟩
  let g := AdjoinRoot.liftAlgHom p (Algebra.ofId R P.Ring) P.X P.hasMap_X.1
  have hf : f P.X = AdjoinRoot.root p := P.lift_X _ _
  have hg : g (AdjoinRoot.root p) = P.X := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hfg : f.comp g = AlgHom.id R _ := by
    apply AlgHom.toRingHom_injective
    apply AdjoinRoot.ringHom_ext
    · ext r
      exact (f.comp g).commutes r
    · exact (congrArg f hg).trans hf
  have hgf : g.comp f = AlgHom.id R _ := P.hom_ext ((congrArg g hf).trans hg)
  exact Algebra.Etale.of_equiv (AlgEquiv.ofAlgHom f g hfg hgf)

end RPH.Ordered
