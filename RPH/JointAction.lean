module

public import RPH.Groups

@[expose] public section

/-! The image of a simultaneous root action and separability across the blocks. -/
noncomputable section
open Polynomial Equiv RPH.Groups
open scoped Classical
namespace RPH.Joint

variable {K I : Type} [Field K] [Fintype I]

def blocks (P : I → K[X]) : Absolute K →* ((i : I) → Perm (RootSpace (P i))) where
  toFun σ i := rootAction (P i) σ
  map_one' := rfl
  map_mul' _ _ := rfl

def Swaps (P : I → K[X]) : Prop :=
  ∀ i, ∀ x y : RootSpace (P i), x ≠ y → ∃ σ : Absolute K,
    rootAction (P i) σ = swap x y ∧ ∀ t, i ≠ t → rootAction (P t) σ = 1

theorem blocks_full (P : I → K[X]) (hs : Swaps P) : Function.Surjective (blocks P) := by
  let g := (MonoidHom.inr Unit ((i : I) → Perm (RootSpace (P i)))).comp (blocks P)
  have h : g.range = ⊤ := by
    apply product_step
    · rintro ⟨⟩
      exact ⟨1,g.range.one_mem⟩
    · intro i
      refine ⟨Ne,?_,?_⟩
      · intro x y
        by_cases e : x = y
        · subst y; exact .refl
        · exact .single (.inl e)
      · intro x y hxy
        obtain ⟨σ,hσ,ht⟩ := hs i x y hxy
        refine ⟨σ,Prod.ext rfl ?_⟩
        dsimp only [Prod.snd]
        change blocks P σ = _
        funext t
        by_cases he : i = t
        · subst t
          rw [Pi.mulSingle_eq_same]
          exact hσ
        · rw [Pi.mulSingle_eq_of_ne (Ne.symm he)]
          exact ht t he
  intro v
  obtain ⟨σ,hσ⟩ := (show (1,v) ∈ g.range by rw [h]; trivial)
  exact ⟨σ,congrArg Prod.snd hσ⟩

theorem all_separable (P : I → K[X]) (hs : Swaps P)
    (hp : ∀ i, 2 ≤ (P i).natDegree) (hsep : ∀ i, (P i).Separable) :
    (∏ i, P i).Separable := by
  refine separable_prod ?_ hsep
  intro i j hij
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K (AlgebraicClosure K) _ _).mpr
  intro a
  by_contra! h
  let x : RootSpace (P i) := ⟨a,mem_rootSet.mpr ⟨(hsep i).ne_zero,h.1⟩⟩
  let z : RootSpace (P j) := ⟨a,mem_rootSet.mpr ⟨(hsep j).ne_zero,h.2⟩⟩
  have hn : Nontrivial (RootSpace (P i)) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [card_rootSet_eq_natDegree (hsep i) (IsAlgClosed.splits _)]; exact hp i)
  obtain ⟨y,hy⟩ := exists_ne x
  obtain ⟨σ,hσ,ht⟩ := hs i x y hy.symm
  apply hy
  apply Subtype.ext
  calc
    y.val = (rootAction (P i) σ x).val := by rw [hσ,swap_apply_left]
    _ = (rootAction (P j) σ z).val := rfl
    _ = x.val := by rw [ht j hij]; rfl

theorem blocks_equal (P : I → K[X]) (hp : ∀ i, P i ≠ 0) (σ τ : Absolute K) :
    blocks P σ = blocks P τ ↔ rootAction (∏ i, P i) σ = rootAction (∏ i, P i) τ := by
  constructor
  · intro h
    ext z
    have hz := aeval_eq_zero_of_mem_rootSet z.property
    rw [map_prod,Finset.prod_eq_zero_iff] at hz
    obtain ⟨i,_,hi⟩ := hz
    let x : RootSpace (P i) := ⟨z.val,mem_rootSet.mpr ⟨hp i,hi⟩⟩
    exact congrArg (fun x : RootSpace (P i) => x.val) (DFunLike.congr_fun (congrFun h i) x)
  · intro h
    funext i
    ext z
    have hz : aeval z.val (∏ i, P i) = 0 := by
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (aeval_eq_zero_of_mem_rootSet z.property)
    let x : RootSpace (∏ i, P i) :=
      ⟨z.val,mem_rootSet.mpr ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => hp i),hz⟩⟩
    exact congrArg (fun x : RootSpace (∏ i, P i) => x.val) (DFunLike.congr_fun h x)

end RPH.Joint
