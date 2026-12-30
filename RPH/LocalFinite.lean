module

public import RPH.LocalRegularity
public import RPH.RegularFinite

@[expose] public section


/-! One quotient map and a finite set of primes suffice for each local frame. -/
noncomputable section
open scoped Classical
open IntermediateField RPH.Coordinate RPH.Kummer Multiplicative RPH.Projection
namespace RPH.GeometricField
variable {s d n : ℕ}

theorem pullbacksAt {k : ℕ} {K : Type} [Field K] [NumberField K] {a : ℕ → Fin k → ℝ}
    (f : LocalFrame a K) (π : (Fin k → K) →ₗ[K] (Fin d → K)) (c : ℕ) (hn : 0 < n) :
    f.pullback π c n = upward hn ∘ f.pullback π c 1 := by
  funext i
  simp only [LocalFrame.pullback,Function.comp_apply,pow_one,map_sum,map_mul,AlgHom.commutes,
    map_prod,map_zpow₀]
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  exact congrArg (fun x : F f.s => x ^ u j) (upward_var hn j).symm

theorem frame_testAt {k : ℕ} {K : Type} [Field K] [NumberField K] {a : ℕ → Fin k → ℝ}
    (f : LocalFrame a K) (π : (Fin k → K) →ₗ[K] (Fin d → K)) (c : ℕ)
    (h : RegularMap (f.pullback π c 1)) :
    ∃ (_ : IsDomain (GeometricRing (Coeffs (f.pullback π c 1)) (F f.s))) (P : Finset ℕ),
      (∀ p ∈ P, p.Prime) ∧
        (Geometric (f.pullback π c) ↔ ∀ p ∈ P, finiteTests (f.pullback π c 1) p) :=
  geometry_test _ (fun _ => pullbacksAt f π c) h

variable {k l : ℕ} {K : Type} [Field K] [NumberField K] {a : ℕ → Fin k → ℝ} (f : LocalFrame a K)

theorem class_testAt (c : ℕ) (P : Split (f.W c) d l) :
    ∃ primes : Finset ℕ, (∀ p ∈ primes, p.Prime) ∧
      (f.GoodAt c ↔ checkClass (f.pullback P.π c 1) primes) := by
  rw [one_projectionAt f c P]
  by_cases h : RegularMap (f.pullback P.π c 1)
  · obtain ⟨hd,S,hS,hiff⟩ := frame_testAt f P.π c h
    exact ⟨S,hS,hiff.trans ⟨fun H => ⟨h.1,hd,H⟩,fun ⟨_,_,H⟩ => H⟩⟩
  exact ⟨∅,by simp,⟨fun H => (h (H 1 Nat.one_pos)).elim,fun ⟨hi,hd,_⟩ =>
    (h ((coordinate_iff _).mpr ⟨hi,hd⟩)).elim⟩⟩

theorem finite_criterionAt :
    ∃ (D L : Fin f.M → ℕ)
      (P : ∀ c : Fin f.M, Split (f.W c) (D c) (L c)) (S : Fin f.M → Finset ℕ),
      (∀ c, D c + L c = k ∧ Module.finrank K (f.W c) = L c ∧ ∀ p ∈ S c, p.Prime) ∧
      (f.Good ↔ ∀ c, checkClass (f.pullback (P c).π c 1) (S c)) := by
  choose D L hd hl P using fun c : Fin f.M => LocalProjection.frame_coordinates f c
  let Q := fun c => (P c).some
  choose S hp hs using fun c : Fin f.M => class_testAt f c (Q c)
  exact ⟨D,L,Q,S,fun c => ⟨hd c,hl c,hp c⟩,
    fun h c => (hs c).mp (h c c.isLt),
    fun h c hc => (hs ⟨c,hc⟩).mpr (h ⟨c,hc⟩)⟩

end RPH.GeometricField
