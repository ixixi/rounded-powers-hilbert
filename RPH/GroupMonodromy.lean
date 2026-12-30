module

public import RPH.GroupContinuation
public import RPH.GroupPencil

@[expose] public section


/-! For shifted monic families the simultaneous monodromy embeds
into the generic block action over the complex rational function field. -/
noncomputable section
open Polynomial Equiv RPH.Ordering RPH.RationalCover RPH.Joint
open scoped Classical unitInterval
namespace RPH.GroupComparison
variable {J : Type} [Fintype J] {f : ℂ[X]} {V : Finset ℂ} {d : ℕ}
  {c b : ℂ} {u : J → ℂ}

theorem monodromy (h : ∀ i, Regular (shifted f b (u i)) (C c) V d)
    (hm : ∀ i, (pencil f c b (u i)).Monic) (t : Base V) :
    let P := fun i => pencil f c b (u i)
    ∃ e : ∀ i, RootSpace (genericLine (P i)) ≃ Fiber (shifted f b (u i)) (C c) V t,
      ∀ q : Actions P, ∀ g : FundamentalGroup (Base V) t,
        (∀ i, (h i).covering.monodromyPerm t g = (e i).permCongr (q i)) →
        ∃ aut : Absolute T, blocks (fun i => genericLine (P i)) aut = q := by
  intro P
  obtain ⟨φ,hφ⟩ := evaluate t.val
  choose e he using fun i => pencil_labels (h i) (hm i) hφ
  refine ⟨e,fun q g hg => ?_⟩
  have hg' (i) (x : RootSpace (genericLine (P i))) :
      (h i).covering.monodromy g.asHom (e i x) = e i (q i x) := by
    change ((h i).covering.monodromyPerm t g) (e i x) = _
    rw [hg,Equiv.permCongr_apply,Equiv.symm_apply_apply]
  generalize g.asHom = w at hg'
  obtain ⟨γ⟩ := w
  choose z hz hi hr h0 h1 using fun i => lift_all (h i) γ
  let y (s : I) (i : J) (x : RootSpace (genericLine (P i))) := z i s (e i x)
  refine continuation hm (fun s => (γ s).val) (continuous_subtype_val.comp γ.continuous)
    (fun s i => pencil_sep (h i) (γ s)) y (fun i x => hz i _) (fun s i =>
      (hi i s).comp (e i).injective) ?_ (a := 0) (b := 1) ?_ (φ := φ) ?_ ?_ q ?_
  · intro s i x
    rw [pencil_specialize,eval_neg]
    exact neg_eq_zero.mpr (hr _ _ _)
  · exact congrArg Subtype.val (γ.target.trans γ.source.symm)
  · rw [γ.source]
    exact hφ
  · intro i x
    exact (h0 i _).trans (he i x)
  · intro i x
    unfold y
    rw [h1,h0]
    exact congrArg (fun z => z.val.val) (hg' i x)

end RPH.GroupComparison
