module

public import RPH.GapDefs
public import RPH.SimplePrimeGap
public import RPH.SimplePrimeSubstitution

@[expose] public section


/-! Translation of the two trace rows in the zero difference space. -/

noncomputable section
open RPH.Projection RPH.Laurent RPH.GenericLaurent RPH.GenericBack
open scoped Classical
namespace RPH.SimplePrime.Gap

variable {K : Type} [Field K] [NumberField K] {c : ℕ} {β : ℝ}

def zeroSplit {W : Submodule K (Fin 2 → K)} (h : W = ⊥) : Split W 2 0 where
  π := LinearMap.id
  pick := Fin.elim0
  injections := fun i => Fin.elim0 i
  kernel := by rw [LinearMap.ker_id,h]
  onto := Function.surjective_id
  rational := by
    intro i j
    refine ⟨if j = i then 1 else 0,?_⟩
    simp [Pi.single_apply,apply_ite]
  pair := by
    constructor
    · intro x y he
      exact congrArg Prod.fst he
    rintro ⟨x,y⟩
    exact ⟨x,Prod.ext rfl (Subsingleton.elim _ _)⟩
  restrict := by
    subst W
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩

theorem zero_recover {W : Submodule K (Fin 2 → K)} (h : W = ⊥)
    {D : Type} [CommRing D] (φ : K →+* D) (Y : Fin 2 → D) (Z : Fin 0 → D) (i : Fin 2) :
    recover (zeroSplit h) φ Y Z i = Y i := by
  have hu (u : Fin 2 → K) : undo (zeroSplit h) (u,0) = u := by
    have he : (u,(0 : Fin 0 → K)) =
        ((zeroSplit h).π.prod (LinearMap.funLeft K K (zeroSplit h).pick)) u :=
      Prod.ext rfl (Subsingleton.elim _ _)
    rw [he]
    exact LinearEquiv.symm_apply_apply _ u
  simp only [recover,hu]
  fin_cases i <;> simp [Pi.single_apply]

variable {a : ℕ → Fin 2 → ℝ} (f : LocalFrame a K)

set_option maxHeartbeats 500000 in
theorem H_squarefree_local (hW : f.W c = ⊥)
    (hr : RowsRobust f (zeroSplit hW))
    (x : K) (w : Roots x → Fin f.s → ℤ)
    (hproj : ∀ j : Fin 2, (∑ u ∈ f.support, algebraMap K (RingOf K f.s 0)
        (f.projected LinearMap.id c u j) * torusMon K 0 u) =
      ∑ i : Roots x, monomial x w c i ^ (j.val+1)) (b₁ b₂ : ℤ) :
    Squarefree (H x w c b₁ b₂) := by
  let b' : Fin 2 → K := ![(b₁ : K),(b₂ : K)]
  have hi (j : Fin 2) : GenericBack.coordinates f (zeroSplit hW)
      (RingHom.id K) b' j =
      (∑ i : Roots x, monomial x w c i ^ (j.val+1)) + algebraMap K _ (b' j) := by
    rw [GenericBack.coordinates,zero_recover,← hproj j]
    rfl
  let _ : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have hs := substitution_squarefree f (zeroSplit hW) (RingHom.id K) b' hr
    (gapPoly_squarefree K)
  simpa [substitution,gapPoly,hi,b',H] using hs

theorem H_squarefree (F : Frame (consecutive β 2) K) (hW : F.localFrame.W c = ⊥)
    (hr : RowsRobust F.localFrame (zeroSplit hW))
    (x : K) (w : Roots x → Fin F.s → ℤ)
    (hproj : ∀ j : Fin 2, (∑ u ∈ F.support, algebraMap K (RingOf K F.s 0)
        (F.localFrame.projected LinearMap.id c u j) * torusMon K 0 u) =
      ∑ i : Roots x, monomial x w c i ^ (j.val+1)) (b₁ b₂ : ℤ) :
    Squarefree (H x w c b₁ b₂) :=
  H_squarefree_local F.localFrame hW hr x w hproj b₁ b₂

end RPH.SimplePrime.Gap
