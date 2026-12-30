module

public import RPH.MonicDegreeRoots
public import RPH.SharpDiscriminant
public import RPH.SharpUniform

@[expose] public section


open Polynomial Filter
namespace RPH
variable {k B D : ℕ} {a : ℕ → Fin k → ℝ} {K : Type} [Field K] [NumberField K]
  {m : ℕ → ℕ} {z : ℕ → Fin k → ℤ}

theorem Ordering.models_eventually (f : LocalFrame a K) (hg : f.Good)
    (hm : StrictMono m) (he : Sublinear m (fun j => logErrorAt a (m j) (z j)))
    {L : ℕ → Type} [∀ j, Field (L j)] [∀ j, NumberField (L j)]
    {F : ∀ j, Family k (L j)} (hf : ∀ j, Admissible B D (F j))
    (hh : Sublinear m (fun j => polyHeight (F j))) :
    let M := fun j => (normalized (F j)).integralNormalization
    (∀ j, totalDegree (M j) ≤ (F j).natDegree * D) ∧
      Sublinear m (fun j => polyHeight (M j)) ∧
      (∀ (i : ℕ → ℕ) (u : ℕ → Fin k →₀ ℕ), Sublinear m (fun j =>
        Height.logHeight₁ (((M j).coeff (i j)).coeff (u j)) / Module.finrank ℚ (L j))) ∧
      (∃ D', ∀ j, (Bounds.disc D (F j)).totalDegree ≤ D') ∧
      (∀ u : ℕ → Fin k →₀ ℕ, Sublinear m (fun j =>
        Height.logHeight₁ ((Bounds.disc D (F j)).coeff (u j)) / Module.finrank ℚ (L j))) ∧
      ∀ᶠ j in atTop, MvPolynomial.eval (fun i => (z j i : L j)) (Bounds.disc D (F j)) ≠ 0 ∧
        (M j).Monic ∧ (generic (M j)).Separable ∧
        (specialize (M j) (z j)).Separable ∧
        (SameAction (generic (M j)) (specialize (M j) (z j)) → Preserved (F j) (z j)) := by
  have hn (j) : F j ≠ 0 := fun h => (Nat.ne_of_gt (hf j).2.1) (by rw [h,natDegree_zero])
  obtain ⟨hh',hc⟩ := Bounds.monic_sublinear hm hn (fun j => (hf j).2.2.2.1) hh
  obtain ⟨D',H,hdisc⟩ := Bounds.disc_bounds k D
  have hb (j) := hdisc _ _ (hn j) (hf j).2.2.2.1
  refine ⟨fun j => Bounds.monic_degree (hf j).2.1 (hf j).2.2.2.1,hh',hc,
    ⟨D',fun j => (hb j).1⟩,fun u => ?_,?_⟩
  · exact ((hh.add (sublinear_const hm 1)).const_mul H).mono
      (fun j => by positivity) (fun j => (hb j).2 (u j))
  filter_upwards [Factor.regular_eventuallyAt f hg hm he hf hh] with j h
  obtain ⟨hmon,_,_,hg',hs',_,_,_,_,_,_,hr⟩ :=
    Ordering.monic_model (hf j).2.1 (hf j).2.2.2.1 (hf j).2.2.2.2 h.1 h.2
  exact ⟨Bounds.disc_nonzero (hf j).2.1 (hf j).2.2.2.1 h.1 h.2,hmon,hg',hs',hr⟩

namespace Ordering

theorem labels_preserved {K : Type} [Field K] [CharZero K] {F : Family k K} (z : Fin k → ℤ)
    (hm : F.Monic) (hg : (generic F).Separable) (h : Preserved F z) :
    ∃ (φ : Points (Params k K) (Functions k K) →+* AlgebraicClosure K)
      (e : RootSpace (generic F) ≃ RootSpace (specialize F z))
      (b : RootSpace (generic F) → Points (Params k K) (Functions k K)),
      φ.comp (algebraMap (Params k K) _) =
        (algebraMap K _).comp (MvPolynomial.eval (fun i => (z i : K))) ∧
      (∀ i, (b i).val = i.val) ∧ (∀ i, φ (b i) = (e i).val) ∧
      (∀ Q : Family k K, Q.Monic → Q ∣ F → ∀ i : RootSpace (generic F),
        i.val ∈ (generic Q).rootSet (AlgebraicClosure (Functions k K)) ↔
          (e i).val ∈ (specialize Q z).rootSet (AlgebraicClosure K)) ∧
      specialImage e = genericImage (generic F) := by
  obtain ⟨φ,e,b,hφ,hb,he,hQ,hi⟩ := monic_labels z hm hg h.2.1
  exact ⟨φ,e,b,hφ,hb,he,hQ,image_eq_of_same e hi h.2.2⟩

end Ordering
end RPH

open Polynomial
namespace RPH.Ordering
variable {k : ℕ} {K : Type} [Field K] [NumberField K]

theorem regular_linear {F : Family k K} {z : Fin k → ℤ}
    (hd : F.natDegree = 1) (hg : (generic F).Separable)
    (he : (specialize F z).natDegree = F.natDegree) (hs : (specialize F z).Separable) :
    Preserved F z := by
  obtain ⟨e,h⟩ := ordering_comparison k K F z hd.ge hg he hs
  have hn : Fintype.card (RootSpace (generic F)) = 1 :=
    (card_rootSet_eq_natDegree hg (IsAlgClosed.splits _)).trans ((generic_degree F).trans hd)
  refine ⟨he,hs,action_of_equal e (Set.Subset.antisymm ?_ h)⟩
  intro τ _
  have ht : τ = 1 := Equiv.ext fun _ => Fintype.card_le_one_iff.mp hn.le _ _
  exact ht.symm ▸ special_one e

end RPH.Ordering
