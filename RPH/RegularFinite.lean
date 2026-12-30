module

public import RPH.RegularTest
public import RPH.RegularEtale
public import RPH.ProjectionChange
public import RPH.Projection

@[expose] public section


/-! A single rational quotient in each residue class suffices.
The finite list of primes is chosen before testing any of the residue vectors. -/
noncomputable section
open scoped Classical
open RPH.Coordinate RPH.Projection
namespace RPH.GeometricField
variable {k d l : ℕ} {K : Type} [Field K] [NumberField K] {a : Fin k → ℝ}
  (f : Frame a K)

theorem one_projection (c : ℕ) (P : Split (f.W c) d l) :
    f.GoodAt c ↔ Geometric (f.pullback P.π c) := by
  refine ⟨fun h => h _ _ P.onto P.rational P.kernel, ?_⟩
  intro h _ ρ hρ _ hker n hn
  exact ProjectionChange.regular f P.π ρ P.onto hρ (P.kernel.trans hker.symm) c n (h n hn)

def checkClass {s : ℕ} (Y : Fin d → F s) (primes : Finset ℕ) : Prop :=
  AlgebraicIndependent ℂ Y ∧ ∃ _ : IsDomain (GeometricRing (Coeffs Y) (F s)),
    ∀ p ∈ primes, finiteTests Y p

theorem class_test (c : ℕ) (P : Split (f.W c) d l) :
    ∃ primes : Finset ℕ, (∀ p ∈ primes, p.Prime) ∧
      (f.GoodAt c ↔ checkClass (f.pullback P.π c 1) primes) := by
  rw [one_projection f c P]
  by_cases h : RegularMap (f.pullback P.π c 1)
  · obtain ⟨hd,S,hS,hiff⟩ := frame_test f P.π c h
    exact ⟨S,hS,hiff.trans ⟨fun H => ⟨h.1,hd,H⟩,fun ⟨_,_,H⟩ => H⟩⟩
  exact ⟨∅,by simp,⟨fun H => (h (H 1 Nat.one_pos)).elim,fun ⟨hi,hd,_⟩ =>
    (h ((coordinate_iff _).mpr ⟨hi,hd⟩)).elim⟩⟩

theorem finite_criterion :
    ∃ (D L : Fin f.M → ℕ)
      (P : ∀ c : Fin f.M, Split (f.W c) (D c) (L c)) (S : Fin f.M → Finset ℕ),
      (∀ c, D c + L c = k ∧ Module.finrank K (f.W c) = L c ∧ ∀ p ∈ S c, p.Prime) ∧
      (f.Good ↔ ∀ c, checkClass (f.pullback (P c).π c 1) (S c)) := by
  choose D L hd hl P using fun c : Fin f.M => frame_coordinates f c
  let Q := fun c => (P c).some
  choose S hp hs using fun c : Fin f.M => class_test f c (Q c)
  exact ⟨D,L,Q,S,fun c => ⟨hd c,hl c,hp c⟩,
    fun h c => (hs c).mp (h c c.isLt),
    fun h c hc => (hs ⟨c,hc⟩).mpr (h ⟨c,hc⟩)⟩

end RPH.GeometricField
