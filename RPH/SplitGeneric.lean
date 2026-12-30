module

public import RPH.Split
public import Mathlib.RingTheory.TensorProduct.Pi

@[expose] public section


/-! The image subgroup of the power map and the resulting splitting
over the generic point, with the same sheets as on the affine base. -/
noncomputable section
open scoped Classical TensorProduct
open RPH.Series RPH.Laurent Multiplicative
namespace RPH.Splitting

theorem power_image (s l n : ℕ) :
    Set.range ((index s l).comp (onLoops s l n)) =
      Set.range (fun u : Fin s → ℤ => ofAdd (n • u)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨γ,rfl⟩
    exact ⟨_,(power_index n γ).symm⟩
  · rintro _ ⟨u,rfl⟩
    refine ⟨FundamentalGroup.fromPath (.mk (turns l u)),?_⟩
    rw [MonoidHom.comp_apply,power_turns,index_turns]

theorem extend_trivial {R S T B ι : Type} [CommRing R] [CommRing S] [CommRing T]
    [CommRing B] [Algebra R B] [Finite ι] (j : R →+* S) (k : S →+* T)
    (h : Trivial B j ι) : Trivial B (k.comp j) ι := by
  let _ := j.toAlgebra
  let _ := k.toAlgebra
  let _ := Fintype.ofFinite ι
  obtain ⟨e⟩ := h
  apply trivial_comp j k
  exact ⟨(Algebra.TensorProduct.congr (AlgEquiv.refl : T ≃ₐ[T] T) e).trans
    (Algebra.TensorProduct.piScalarRight S T T ι)⟩

theorem generic_trivial {s l : ℕ} (h : Comparison) {E F : Type} [Field E] [Field F]
    [Countable F] [CharZero F] [IsAlgClosed F] (j : E →+* F)
    (B : Type) [CommRing B] [Algebra (RingOf E s l) B]
    [Module.Finite (RingOf E s l) B] [Algebra.Etale (RingOf E s l) B] :
    ∃ (n : ℕ) (hn : 0 < n) (ι : Type), Finite ι ∧
      Trivial B (power s l j n) ι ∧
      Trivial B ((substitution s l j hn).comp (algebraMap (RingOf E s l) _)) ι := by
  obtain ⟨n,hn,ι,hι,ht⟩ := geometric_trivial (s := s) (l := l) h j B
  have he : (substitution s l j hn).comp (algebraMap (RingOf E s l) _) =
      (generic F s l).comp (power s l j n) := RingHom.ext fun x => substitution_apply j hn x
  exact ⟨n,hn,ι,hι,ht,he.symm ▸ extend_trivial _ _ ht⟩

end RPH.Splitting
