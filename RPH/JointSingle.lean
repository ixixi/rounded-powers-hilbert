module

public import RPH.JointTransport

@[expose] public section

/-! Individual transpositions in a single algebraic closure. -/
noncomputable section
open Polynomial Equiv RPH.Groups
open scoped Classical
namespace RPH.Joint
variable {I : Type} {d : ℕ}
variable {k : ℕ} [Fintype I]

theorem generic_swap (hd : d ≤ k) (hd' : 0 < d) (c b : Fin d → ℤ) (hc : ∀ a, c a ≠ 0)
    (Q : I → Family k ℚ) (hm : ∀ i, (Q i).Monic)
    (hp : ∀ i, 1 ≤ (Q i).natDegree) (hs : ∀ i, (generic (Q i)).Separable)
    (h : ∀ i l : Fin d, i ≠ l → ∀ t, Good (i.castLE hd) (l.castLE hd)
      ((Q t).map (model hd c b).toRingHom))
    (x y : RootSpace (generic (factor hd c b))) (hxy : x ≠ y) :
    ∃ σ : Absolute (Functions k ℚ), rootAction (generic (factor hd c b)) σ = swap x y ∧
      ∀ t, rootAction (generic (Q t)) σ = 1 := by
  let M := model hd c b
  let P (t) := (Q t).map M.toRingHom
  have hM : Function.Injective M.toRingHom := model_injective hd hd' c b hc
  have hmon (t) : (P t).Monic := (hm t).map _
  have hpos (t) : 1 ≤ (P t).natDegree := by
    rw [show (P t).natDegree = _ from (hm t).natDegree_map _]
    exact hp t
  have hsep (t) : (generic (P t)).Separable := generic_map_sep _ hM (hp t) (hs t)
  refine fraction_swap (K := Functions k ℚ) M.toRingHom hM (factor hd c b) Q
    (fun i : Fin d => MvPolynomial.X (i.castLE hd))
    ((factor_model hd c b hc).trans (elem_prod hd)) hsep ?_ x y hxy
  intro i l hil
  have hfix (t) : (P t).map (flip hd i l).toRingHom = P t := by
    have em : (flip hd i l).toRingHom.comp M.toRingHom = M.toRingHom :=
      RingHom.ext (flip_model hd i l c b)
    unfold P
    rw [map_map,em]
  obtain ⟨σ,hσ,hp'⟩ := model_inertia hd i l P hmon hpos hsep (h i l hil) hfix
  refine ⟨σ,fun v => ?_,fun t => ?_,hp'⟩
  · exact (hσ (M v)).trans (congrArg _ (flip_model hd i l c b v))
  · exact (hσ _).trans (congrArg _ (flip_first hd i l t))

theorem singles (d : I → ℕ) (hd : ∀ i, 2 ≤ d i ∧ d i ≤ k)
    (c b : Coeff) (u : I → ℤ) (hc : ∀ i a, c (d i) a ≠ 0) (hu : Distinct d u)
    (l : I) (x y : RootSpace (generic (factors d hd c b u l))) (hxy : x ≠ y) :
    ∃ σ : Absolute (Functions k ℚ),
      rootAction (generic (factors d hd c b u l)) σ = swap x y ∧
      ∀ t, l ≠ t → rootAction (generic (factors d hd c b u t)) σ = 1 := by
  let T := {t : I // l ≠ t}
  let Q (t : T) := factors d hd c b u t.val
  have h1 (t) : 0 < d t := by have := (hd t).1; omega
  have hm (t : T) : (Q t).Monic ∧ (Q t).natDegree = d t.val :=
    factor_shape _ (h1 _) _ _
  have hp (t : T) : 1 ≤ (Q t).natDegree := by rw [(hm t).2]; exact h1 _
  have hs (t : T) : (generic (Q t)).Separable := sep_factor _ (h1 _) _ _ (hc _)
  obtain ⟨σ,hσ,hq⟩ := generic_swap (hd l).2 (h1 l) (c (d l)) (offset (b (d l)) (u l))
    (hc l) Q (fun t => (hm t).1) hp hs
    (fun i j hij t => other_good d hd c b u hc hu l t.val t.property i j hij) x y hxy
  exact ⟨σ,hσ,fun t ht => hq ⟨t,ht⟩⟩

end RPH.Joint
