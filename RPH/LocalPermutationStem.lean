module

public import RPH.LocalPermutationTrack
public import RPH.RationalCoverAction

@[expose] public section


/-! The same stem transports both levels of a tower of coverings. -/
noncomputable section
open Polynomial Equiv Topology RPH.RationalCover
open RPH.Meridian (Radius Based)
open scoped Classical unitInterval
namespace RPH.LocalPermutation

variable {E : Type} [TopologicalSpace E] {V : Finset ℂ} {π : E → Base V}
  {p q : ℂ[X]} {d : ℕ} {v : ↥V} {t u : Base V} {J : Type} {m : Perm J}

def along (g : IsCoveringMap π) (P : Path t u) :
    ↥(π ⁻¹' {t}) ≃ ↥(π ⁻¹' {u}) :=
  Equiv.ofBijective _ (g.monodromy_bijective (.mk P))

theorem stem (g : IsCoveringMap π) (b : Based t v) (y : π ⁻¹' {t}) :
    along g b.stem (g.monodromyPerm t b.cls y) =
      g.monodromy (.mk b.radius.circle) (along g b.stem y) := by
  change g.monodromy (.mk b.stem)
    (g.monodromy (.mk ((b.stem.trans b.radius.circle).trans b.stem.symm)) y) =
    g.monodromy _ (g.monodromy (.mk b.stem) y)
  rw [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_trans,
    g.monodromy_trans_apply,g.monodromy_trans_apply,
    ← g.monodromy_trans_apply (.mk b.stem.symm) (.mk b.stem)]
  change g.monodromy ((Path.Homotopic.Quotient.mk b.stem).symm.trans (.mk b.stem)) _ = _
  rw [Path.Homotopic.Quotient.symm_trans,g.monodromy_refl,id_eq]

structure Tower (p q : ℂ[X]) {V : Finset ℂ} {E : Type} [TopologicalSpace E]
    (π : E → Base V) where
  cov : IsCoveringMap π
  r : E → Total p q V
  cont : Continuous r
  over : ∀ a, projection p q V (r a) = π a

namespace Tower
variable (D : Tower p q π)

def block (y : π ⁻¹' {t}) : Fiber p q V t :=
  ⟨D.r y.val,(D.over y.val).trans y.property⟩

theorem along_block (h : Regular p q V d) (P : Path t u) (y : π ⁻¹' {t}) :
    D.block (along D.cov P y) = along h.covering P (D.block y) :=
  Subtype.ext (transport D.cov h.covering D.r D.cont D.over (.mk P) y (D.block y) rfl)

theorem block_lift (h : Regular p q V d) (R : Radius v) (T : Track p q R m)
    (y : π ⁻¹' {R.start}) (i : J) (he : D.block y = T.e i) :
    ∃ A : C(I,E), A 0 = y.val ∧ A 1 = (D.cov.monodromy (.mk R.circle) y).val ∧
      ∀ u, D.r (A u) = T.path i u := by
  let A := D.cov.liftPath R.circle y.val (R.circle.source.trans y.property.symm)
  refine ⟨A,D.cov.liftPath_zero ..,rfl,?_⟩
  have h0 : D.r (A 0) = (T.e i).val := by
    rw [show A 0 = y.val from D.cov.liftPath_zero ..]
    exact congrArg Subtype.val he
  let B : C(I, Total p q V) := ⟨D.r ∘ A,D.cont.comp A.continuous⟩
  have hb : projection p q V ∘ B = R.circle := by
    funext u
    change projection p q V (D.r (A u)) = _
    rw [D.over]
    exact congrFun (D.cov.liftPath_lifts ..) u
  have eq : B = T.path i :=
    ((h.covering.eq_liftPath_iff' (R.circle.source.trans (T.e i).property.symm)).mpr
      ⟨hb,h0⟩).trans ((h.covering.eq_liftPath_iff' _).mpr ⟨funext (T.base i),T.start i⟩).symm
  exact fun u => DFunLike.congr_fun eq u

end Tower

theorem Track.transport (h : Regular p q V d) {R : Radius v} (T : Track p q R m)
    (i : J) : h.covering.monodromy (.mk R.circle) (T.e i) = T.e (m i) :=
  Subtype.ext ((h.covering.monodromy_eq_apply_one (Γ := T.path i)
    (funext (T.base i)) (T.start i)).trans (T.finish i))

end RPH.LocalPermutation
