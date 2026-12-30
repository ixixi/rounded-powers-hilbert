module

public import RPH.GroupRestriction

@[expose] public section


/-! The splitting field for all earlier degrees embeds into any field
where those polynomials split. The permutations over that larger field
persist over the earlier splitting field. -/
noncomputable section
open Polynomial Equiv
open scoped Classical
namespace RPH.Joint
variable {K L I : Type} [Field K] [Field L]

theorem descend_blocks (P : I → K[X]) (f : K →+* L)
    (hs : Function.Surjective (blocks (fun i => (P i).map f))) :
    Function.Surjective (blocks P) := by
  obtain ⟨e,he⟩ := restrict_permutations P f
  intro w
  obtain ⟨τ,hτ⟩ := hs fun i => (e i).permCongr (w i)
  obtain ⟨σ,hσ⟩ := he τ
  exact ⟨σ,funext fun i => (e i).permCongr.injective ((hσ i).trans (congrFun hτ i))⟩

variable [Fintype I]

abbrev earlier (d : I → ℕ) (P : I → K[X]) (r : ℕ) :=
  (∏ i : {i // d i < r}, P i.val).SplittingField

theorem earlier_lift (d : I → ℕ) (P : I → K[X]) (r : ℕ) (f : K →+* L)
    (hs : ∀ i, d i < r → ((P i).map f).Splits) :
    ∃ u : earlier d P r →+* L, u.comp (algebraMap K _) = f := by
  let _ := f.toAlgebra
  let Q := ∏ i : {i // d i < r}, P i.val
  have h : (Q.map f).Splits := by
    unfold Q
    rw [Polynomial.map_prod]
    exact Splits.prod fun i _ => hs _ i.property
  let u : Q.SplittingField →ₐ[K] L := IsSplittingField.lift Q.SplittingField Q h
  exact ⟨u.toRingHom,RingHom.ext u.commutes⟩

theorem over_earlier (d : I → ℕ) (P : I → K[X]) (r : ℕ) (f : K →+* L)
    (hprev : ∀ i, d i < r → ((P i).map f).Splits)
    (hnew : Function.Surjective (blocks (fun i : {i // d i = r} => (P i.val).map f))) :
    Function.Surjective (blocks (fun i : {i // d i = r} =>
      (P i.val).map (algebraMap K (earlier d P r)))) := by
  obtain ⟨u,hu⟩ := earlier_lift d P r f hprev
  let T (i : {i // d i = r}) := (P i.val).map (algebraMap K (earlier d P r))
  have he : (fun i => (T i).map u) = fun i => (P i.val).map f := by
    funext i
    unfold T
    rw [Polynomial.map_map,hu]
  exact descend_blocks T u (Eq.mpr
    (congrArg (fun q => Function.Surjective (blocks q)) he) hnew)

end RPH.Joint
