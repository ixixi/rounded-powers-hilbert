module

public import RPH.RationalCoverGroup

@[expose] public section


/-! Simultaneous continuous motion of all roots in a regular fibre. -/
noncomputable section
open Polynomial Equiv RPH.RationalCover
open scoped Classical unitInterval
namespace RPH.GroupComparison

variable {p q : ℂ[X]} {V : Finset ℂ} {d : ℕ} {t : Base V}

theorem lift_all (h : Regular p q V d) (γ : Path t t) :
    ∃ y : I → Fiber p q V t → ℂ,
      (∀ z, Continuous fun s => y s z) ∧ (∀ s, Function.Injective (y s)) ∧
      (∀ s z, (p - C (γ s).val * q).eval (y s z) = 0) ∧
      (∀ z, y 0 z = z.val.val) ∧
      (∀ z, y 1 z = (h.covering.monodromy (.mk γ) z).val.val) := by
  let F (z : Fiber p q V t) := h.covering.liftPath γ z.val (γ.source.trans z.property.symm)
  have h0 (z) : F z 0 = z.val := h.covering.liftPath_zero ..
  have he (z) : projection p q V ∘ F z = γ := h.covering.liftPath_lifts ..
  refine ⟨fun s z => (F z s).val,fun z => continuous_subtype_val.comp (F z).continuous,
    ?_,?_,fun z => congrArg Subtype.val (h0 z),fun z => rfl⟩
  · intro s a b e
    have hh := h.covering.eq_of_comp_eq (F a).continuous (F b).continuous
      ((he a).trans (he b).symm) s (Subtype.ext e)
    exact Subtype.ext ((h0 a).symm.trans ((congrFun hh 0).trans (h0 b)))
  · intro s z
    exact fiber_root (γ s) ⟨F z s,congrFun (he z) s⟩

end RPH.GroupComparison
