module

public import RPH.SymmetricVieta

@[expose] public section


/-! One finite family of integral templates suffices for every field, every
admissible polynomial, and every allowed choice of the two labels. -/
noncomputable section
open Polynomial Equiv
open scoped Classical
namespace RPH.Symmetric
open Bounds Labels
variable {k D : ℕ} {K : Type} [Field K]

abbrev Choices (D : ℕ) :=
  Σ d : Fin (D+1),
    Fin (Labels.bound d.val.factorial d.val + 1) ×
    Fin (Labels.bound (2^d.val.factorial) d.val.factorial + 1) ×
    Fin (d.val.factorial + 1)

def template (k D : ℕ) (i : Choices D) : Template k (Index k) :=
  built (input k D) i.1.val i.2.1.val i.2.2.1.val i.2.2.2.val

theorem choice_limit {F : Family k K} (hs : (generic F).Separable) :
    (genericImage (generic F)).ncard ≤ F.natDegree.factorial := by
  have hc : Fintype.card (RootSpace (generic F)) = F.natDegree :=
    (card_rootSet_eq_natDegree hs (IsAlgClosed.splits _)).trans (generic_degree F)
  refine (Set.ncard_le_card _).trans ?_
  rw [Nat.card_eq_fintype_card,Fintype.card_perm,hc]

theorem symmetric_bounds (k B D : ℕ) : SymmetricBounds k B D := by
  obtain ⟨D',hd,C',hc,h⟩ := Bounds.uniform (template k D)
  refine ⟨D',hd,C',hc,?_⟩
  intro z K fld num F hF hdeg hsep e t s j ht hs _ hj
  have hf : F ≠ 0 := by
    intro h
    exact (Nat.ne_of_gt hF.2.1) (by rw [h,natDegree_zero])
  have hD := hF.2.2.2.1
  have hg := hF.2.2.2.2
  let i : Choices D :=
    ⟨⟨F.natDegree,Nat.lt_succ_of_le (hF.2.2.1.trans hD)⟩,⟨t,Nat.lt_succ_of_le ht⟩,
      ⟨s,Nat.lt_succ_of_le hs⟩,⟨j,Nat.lt_succ_of_le (hj.trans (choice_limit hg))⟩⟩
  have hu := h K F hf i
  dsimp only [i,template,applyAt] at hu
  rw [built_map] at hu
  have hi := apply_input (normalized F) ((normalized_degree hf).trans_le hD)
  unfold applyAt at hi
  rw [hi] at hu
  exact ⟨built (normalized F) F.natDegree t s j,hu.1,hu.2,
    specialization hf (algebraMap _ (Functions k K)) (generic_degree F) hg
      (Equiv.refl _) t s j,
    specialization hf (MvPolynomial.eval (fun i => (z i : K))) hdeg hsep e t s j⟩

theorem construction (h : OrderingComparison k) (B D : ℕ) : ResolventConstruction k B D :=
  RPH.construction h (symmetric_bounds k B D)

theorem uniform {a : Fin k → ℝ} (hn : MovingNonzero a) (hroot : RootExclusion a)
    (hspec : OrderingComparison k) : Uniform a :=
  uniform_from_resolvents (Bounds.regular hn) hroot fun B D _ _ => construction hspec B D

end RPH.Symmetric
