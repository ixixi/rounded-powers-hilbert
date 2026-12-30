module

public import RPH.RationalCover

@[expose] public section


/-! Naturality of parallel transport, including a test for deck permutations in coordinates. -/
noncomputable section
open Equiv
namespace RPH.RationalCover

variable {E F B : Type*} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace B]
  {p : E → B} {q : F → B}

theorem transport (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (D : E → F) (hc : Continuous D) (he : ∀ x, q (D x) = p x)
    {t s : B} (γ : Path.Homotopic.Quotient t s) (a : p ⁻¹' {t}) (b : q ⁻¹' {t})
    (hab : D a.val = b.val) :
    D (hp.monodromy γ a).val = (hq.monodromy γ b).val := by
  obtain ⟨γ⟩ := γ
  let Γ := hp.liftPath γ a.val (γ.source.trans a.property.symm)
  refine (hq.monodromy_eq_apply_one (γ := γ) (e := b)
    (Γ := ContinuousMap.comp ⟨D, hc⟩ Γ) ?_ ?_).symm
  · funext u
    change q (D (Γ u)) = γ u
    rw [he]
    exact congrFun (hp.liftPath_lifts γ a.val (γ.source.trans a.property.symm)) u
  · change D (Γ 0) = b.val
    rw [show Γ 0 = a.val from hp.liftPath_zero .., hab]

theorem commutes (hp : IsCoveringMap p) (D : E → E)
    (hc : Continuous D) (he : ∀ x, p (D x) = p x)
    {t : B} {S : Type*} (e : ↥(p ⁻¹' {t}) ≃ S) (k : Perm S)
    (hk : ∀ a, D a.val = (e.symm (k (e a))).val)
    (γ : FundamentalGroup B t) : Commute (e.permCongr (hp.monodromyPerm t γ)) k := by
  apply Perm.ext
  intro x
  obtain ⟨a, rfl⟩ := e.surjective x
  rw [Perm.mul_apply, Perm.mul_apply, permCongr_apply, permCongr_apply, symm_apply_apply]
  apply e.symm.injective
  rw [symm_apply_apply]
  apply Subtype.ext
  rw [← hk]
  exact (transport hp hp D hc he γ.asHom a _ (hk a)).symm

end RPH.RationalCover
