module

public import RPH.ConjugateProduct

@[expose] public section


/-! Extend a single evaluation to the integral closure. This permits
lifting a special root simultaneously through every conjugate, even at a
point of bad reduction. -/
noncomputable section
open Polynomial Module
open scoped Classical
namespace RPH.Conjugate
variable {k : ℕ} {K L : Type} [Field K] [NumberField K] [Field L] [CharZero L]
    [Algebra (Params k ℚ) L] [IsScalarTower ℚ (Params k ℚ) L]

abbrev Integers (k : ℕ) (L : Type) [Field L] [Algebra (Params k ℚ) L] :=
  ↥(integralClosure (Params k ℚ) L)

def constant (k : ℕ) [Algebra (Params k ℚ) L] [IsScalarTower ℚ (Params k ℚ) L]
    (σ : Emb K L) : K →+* Integers k L :=
  σ.toRingHom.codRestrict (integralClosure (Params k ℚ) L)
    (fun a => ((Algebra.IsIntegral.isIntegral (R := ℚ) a).map σ).tower_top)

def integral_eval (σ : Emb K L) : Params k K →+* Integers k L :=
  MvPolynomial.eval₂Hom (constant k σ) (fun i => algebraMap (Params k ℚ) _ (MvPolynomial.X i))

def out (k : ℕ) (L : Type) [Field L] [Algebra (Params k ℚ) L] : Integers k L →+* L :=
  (integralClosure (Params k ℚ) L).val.toRingHom

def point (k : ℕ) (L : Type) [Field L] [Algebra (Params k ℚ) L] (i : Fin k) : L :=
  algebraMap (Params k ℚ) L (MvPolynomial.X i)

theorem out_eval (σ : Emb K L) :
    (out k L).comp (integral_eval σ) = evaluate (point k L) σ := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,integral_eval,evaluate,MvPolynomial.eval₂Hom_C,
      MvPolynomial.eval₂Hom_C]
    rfl
  intro i
  rw [RingHom.comp_apply,integral_eval,evaluate,MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_X']
  rfl

theorem integral_root {F : Family k K} (hm : F.Monic) (σ : Emb K L)
    {x : L} (hx : (F.map (evaluate (point k L) σ)).IsRoot x) :
    IsIntegral (Params k ℚ) x := by
  refine isIntegral_trans (A := Integers k L) _ ⟨F.map (integral_eval σ),hm.map _,?_⟩
  rw [← eval_map]
  change eval x ((F.map (integral_eval σ)).map (out k L)) = 0
  rw [Polynomial.map_map,out_eval]
  exact hx

theorem integral_split [IsAlgClosed L] {F : Family k K} (hm : F.Monic) (σ : Emb K L) :
    (F.map (integral_eval (k := k) σ)).Splits := by
  apply Splits.of_splits_map_of_injective
    (show Function.Injective (out k L) from Subtype.val_injective) (IsAlgClosed.splits _)
  intro x hx
  rw [Polynomial.map_map,out_eval,mem_roots (hm.map _).ne_zero] at hx
  exact ⟨⟨x,integral_root hm σ hx⟩,rfl⟩

theorem lift_tuple [IsAlgClosed L] {F : Family k K} (hm : F.Monic)
    {z : Fin k → ℤ} {y : K} (hy : (specialize F z).IsRoot y)
    (φ : Integers k L →+* AlgebraicClosure ℚ)
    (hφ : φ.comp (algebraMap (Params k ℚ) _) =
      (algebraMap ℚ _).comp (MvPolynomial.eval (fun i => (z i : ℚ)))) :
    ∃ v : Emb K L → Integers k L,
      Valid F (point k L) (fun σ => out k L (v σ)) ∧ ∀ σ, φ (v σ) = φ (constant k σ y) := by
  have h (σ : Emb K L) : ∃ a : Integers k L, (F.map (integral_eval σ)).IsRoot a ∧
      φ a = φ (constant k σ y) := by
    have hg : φ.comp (integral_eval σ) =
        (φ.comp (constant k σ)).comp (MvPolynomial.eval (fun i => (z i : K))) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [integral_eval]
      intro i
      rw [RingHom.comp_apply,integral_eval,MvPolynomial.eval₂Hom_X',
        ← RingHom.comp_apply,hφ]
      simp
    have hr : ((F.map (integral_eval σ)).map φ).IsRoot (φ (constant k σ y)) := by
      rw [Polynomial.map_map,hg,← Polynomial.map_map]
      exact hy.map (f := φ.comp (constant k σ))
    rw [← mem_roots ((hm.map _).map _).ne_zero,
      ← (hm.map _).roots_map_of_card_eq_natDegree φ (integral_split hm σ).natDegree_eq_card_roots.symm,
      Multiset.mem_map] at hr
    obtain ⟨x,hx,h⟩ := hr
    exact ⟨x,(mem_roots (hm.map _).ne_zero).mp hx,h⟩
  choose v hv he using h
  refine ⟨v,fun σ => ?_,he⟩
  rw [← out_eval,← Polynomial.map_map]
  exact (hv σ).map

end RPH.Conjugate
