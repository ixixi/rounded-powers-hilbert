module

public import RPH.LocalPermutationGroup

@[expose] public section


/-! The simultaneous action for all shifts of one degree. -/
noncomputable section
open Polynomial Equiv RPH.RationalCover
open scoped Classical
namespace RPH.LocalPermutation

variable {I : Type} [Fintype I] {f : ℂ[X]} {d : ℕ} {V : Finset ℂ}
    {t : Base V} {c b : ℂ} {u : I → ℂ}

abbrev shiftedAction (h : ∀ i, Regular (shifted f b (u i)) (C c) V d) (t : Base V) :=
  together (fun i => (h i).covering.monodromyPerm t)

def AtShift (h : ∀ i, Regular (shifted f b (u i)) (C c) V d)
    (v : ↥V) (i : I) (γ : FundamentalGroup (Base V) t) : Prop :=
  (v.val ∈ Critical.branches f c b (u i) ∧ ((h i).covering.monodromyPerm t γ).IsSwap) ∨
    (h i).covering.monodromyPerm t γ = 1

omit [Fintype I] in
theorem shifted_local (hf : f.natDegree = d) (hc : c ≠ 0)
    (hs : Critical.Simple f.derivative f) (h : ∀ i, Regular (shifted f b (u i)) (C c) V d)
    (v : ↥V) (i : I) (t : Base V) : Near v (AtShift (t := t) h v i) := by
  by_cases he : v.val ∈ Critical.branches f c b (u i)
  · obtain ⟨δ,hδ,hh⟩ := (shifted_branch hf hc hs he).swap (h i) t (v := v)
    exact ⟨δ,hδ,fun b hb => .inl ⟨he,hh b hb⟩⟩
  · obtain ⟨δ,hδ,hh⟩ := (shifted_other hf hc he).fixed (h i) t (v := v)
    exact ⟨δ,hδ,fun b hb => .inr (hh b hb)⟩

theorem shifted_full (hf : f.natDegree = d) (hc : c ≠ 0)
    (hs : Critical.Simple f.derivative f)
    (hd : Pairwise (fun i j => Disjoint (Critical.branches f c b (u i))
      (Critical.branches f c b (u j))))
    (h : ∀ i, Regular (shifted f b (u i)) (C c) V d) (t : Base V) :
    Function.Surjective (shiftedAction h t) := by
  let P (v : ↥V) (γ : FundamentalGroup (Base V) t) := ∀ i, AtShift h v i γ
  have hp (v) : Near v (P v) := Near.all (fun i => shifted_local hf hc hs h v i t)
  obtain ⟨γ,hg,hh⟩ := generators (Equiv.refl _) P hp
  let _ (i : I) : Finite (Fiber (shifted f b (u i)) (C c) V t) := (h i).finite t
  refine full_product (fun i => (h i).covering.monodromyPerm t)
    (fun i => (h i).transitive t) γ hg ?_ ?_
  · intro v i
    exact (hh v i).symm.imp_right And.right
  · intro v i hi j hne
    have hm := ((hh v i).resolve_right hi).1
    exact (hh v j).resolve_left fun hj => Set.disjoint_left.mp (hd hne) hj.1 hm

def omitted (f : ℂ[X]) (c b : ℂ) (u : I → ℤ) :=
  commonPoints f c b (Finset.univ.image (fun i => (u i : ℂ)))

omit [Fintype I] in
theorem generic_disjoint (hd : 2 ≤ d) (v : Fin (d-1) → ℂ)
    (hi : AlgebraicIndependent ℚ v) (hc : c ≠ 0) (b : ℂ)
    (u : I → ℤ) (hu : Function.Injective u) :
    Pairwise (fun i j => Disjoint (Critical.branches (Critical.form d v) c b (u i))
      (Critical.branches (Critical.form d v) c b (u j))) := by
  intro i j he
  have hn : (u j : ℚ) - u i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hu.ne he.symm)
  have hs : ∀ x ∈ ({(u j : ℚ) - u i} : Finset ℚ), x ≠ 0 :=
    fun x hx => (Finset.mem_singleton.mp hx).symm ▸ hn
  apply Critical.branches_disjoint b hc
  simpa only [map_sub,map_intCast] using
    (Critical.group hd _ hs v hi).2.1 _ (Finset.mem_singleton_self _)

theorem generic_cover (hd : 2 ≤ d) (v : Fin (d-1) → ℂ)
    (hi : AlgebraicIndependent ℚ v) (hc : c ≠ 0) (b : ℂ)
    (u : I → ℤ) (i : I) :
    Regular (shifted (Critical.form d v) b (u i)) (C c)
      (omitted (Critical.form d v) c b u) d :=
  shifted_common (by omega) (Critical.form_degree hd _)
    (Critical.group hd (∅ : Finset ℚ) (by simp) v hi).1 hc _ _ _
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

theorem simultaneous (hd : 2 ≤ d) (v : Fin (d-1) → ℂ)
    (hi : AlgebraicIndependent ℚ v) (a k : ℤ) (ha : a ≠ 0)
    (u : I → ℤ) (hu : Function.Injective u)
    (t : Base (omitted (Critical.form d v) a k u)) :
    Function.Surjective (shiftedAction (generic_cover hd v hi
      (show (a : ℂ) ≠ 0 by exact_mod_cast ha) k u) t) := by
  have hc : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  exact shifted_full (Critical.form_degree hd _) hc
    (Critical.group hd (∅ : Finset ℚ) (by simp) v hi).1
    (generic_disjoint hd v hi hc _ u hu) _ t

end RPH.LocalPermutation
