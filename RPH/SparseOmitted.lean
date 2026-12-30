module

public import RPH.SparseDifferentiate
public import RPH.SparseEvaluation
public import RPH.SparseRankBound

@[expose] public section


/-! Row independence survives the removal of any one column on the respective torus. -/
noncomputable section
open scoped Classical
open RPH.Laurent AddMonoidAlgebra Finset
namespace RPH.Sparse
variable {s d J N : ℕ} {I : Type}

def Omitting (M : I → Fin d → R s) (a : I) :=
  ∀ L : Fin d → Fr s, (∀ i, i ≠ a → (∑ j, L j * algebraMap (R s) (Fr s) (M i j)) = 0) →
    ∀ j, L j = 0

def OmittingTwo (M : I → Fin d → R s) (a b : I) :=
  ∀ L : Fin d → Fr s, (∀ i, i ≠ a → i ≠ b →
    (∑ j, L j * algebraMap (R s) (Fr s) (M i j)) = 0) → ∀ j, L j = 0

theorem OmittingTwo.symm {M : I → Fin d → R s} {a b : I}
    (h : OmittingTwo M a b) : OmittingTwo M b a :=
  fun L hL => h L fun i ha hb => hL i hb ha

theorem omit_V [Fintype I] (hn : 0 < N) (u : I → Fin s → ℤ) (A B : Fin J → I → Vec d)
    (hf : rI (mixedV A B) univ = d)
    (hr : ∀ S : Finset I, S ≠ univ → S.card + d < Fintype.card I + rI (mixedV A B) S)
    (a : I) (hy : ∀ t : Finset (Fr s), (∀ i, i ≠ a →
      IsAlgebraic (generated t) (algebraMap (R s) (Fr s) (vecMon (u i) 1 1))) →
      Fintype.card I - 1 ≤ t.card) :
    Omitting (V u N A B) a := by
  let φ := IsScalarTower.toAlgHom ℂ (R s) (Fr s)
  intro L hL
  refine free_rank hn A B hf hr (fun i => φ (vecMon (u i) 1 1)) (univ.erase a)
    (fun t h => hy t fun i hi => h i (mem_erase.mpr ⟨hi,mem_univ i⟩)) L ?_
  intro i hi
  simp_rw [← evaluateV]
  exact hL i (mem_erase.mp hi).1

theorem omit_standard (hn : 0 < N) (A B : Fin J → Fin s → Vec d)
    (hf : rI (mixedV A B) univ = d)
    (hr : ∀ S : Finset (Fin s), S ≠ univ → S.card + d < s + rI (mixedV A B) S)
    (a : Fin s) : Omitting (V standard N A B) a := by
  refine omit_V hn standard A B hf (by simpa using hr) a ?_
  intro t ht
  rw [Fintype.card_fin]
  simp only [phase_standard] at ht
  let y := algebraMap (R s) (Fr s) (varT a)
  have h : s ≤ (insert y t).card := by
    apply enough_fraction
    intro i
    by_cases he : i = a
    · subst i
      exact enlarge_mem _ (mem_insert_self _ _)
    · exact enlarge (subset_insert _ _) (ht i he)
  have hl := card_insert_le y t
  omega

theorem omit_fixed (hn : 0 < N) (A : Fin J → (Fin s ⊕ Unit) → Vec d)
    (hf : rI (fixedV A) univ = d)
    (hr : ∀ S : Finset (Fin s ⊕ Unit), S ≠ univ → S.card + d < s+1 + rI (fixedV A) S)
    (a : Fin s ⊕ Unit) : Omitting (V fixedShape N A 0) a := by
  refine omit_V hn fixedShape A 0 (by rwa [mixed_fixed]) (by simpa [mixed_fixed] using hr) a ?_
  intro t ht
  let Y := fun i : Fin s ⊕ Unit => algebraMap (R s) (Fr s) (vecMon (fixedShape i) 1 1)
  have hy : ∏ i, Y i = 1 := by unfold Y; rw [← map_prod,prod_fixed,map_one]
  have hh := determined Y hy t a ht
  simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit,Nat.add_sub_cancel]
  apply enough_fraction
  intro i
  have hi := hh (.inl i)
  change IsAlgebraic _ (algebraMap _ _ (vecMon (standard i) 1 1)) at hi
  rw [phase_standard] at hi
  exact hi

end RPH.Sparse
