module

public import RPH.TraceDescent

@[expose] public section


/-! A rational polynomial with the conjugate sums as roots. The selected
weight and polynomial are common to all specialization points. -/
noncomputable section
open Polynomial Module
open scoped Classical
namespace RPH.Conjugate
variable {k : ℕ} {K : Type} [Field K] [NumberField K]

def rationalInclusion (k : ℕ) (K : Type) [Field K] [NumberField K] :
    Params k ℚ →+* Ω k K :=
  (inclusion k K).comp (MvPolynomial.map (algebraMap ℚ K))

def Model (F : Family k K) (c : K) (Q : Family k ℚ) : Prop :=
  Q.Monic ∧ (generic Q).Separable ∧ (∀ y, ¬ (generic Q).IsRoot y) ∧
    (∀ z y, (specialize F z).IsRoot y → (specialize Q z).IsRoot (Algebra.trace ℚ K (c*y))) ∧
    ∃ _ : Fintype (Tuples F (indets k K)),
      Q.map (rationalInclusion k K) = product F (indets k K) c

theorem product_congr {L : Type} [Field L] [CharZero L] {F : Family k K}
    {w v : Fin k → L} (h : w = v)
    [a : Fintype (Tuples F w)] [b : Fintype (Tuples F v)] (c : K) :
    product F w c = product F v c := by
  subst v
  cases Subsingleton.elim a b
  rfl

attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem model_of_separated {F : Family k K} (hm : F.Monic)
    (hn : ∀ y, ¬ (generic F).IsRoot y) [Fintype (Tuples F (indets k K))] {c : K}
    (hi : Function.Injective (fun x : Tuples F (indets k K) => value c x.val)) :
    ∃ Q : Family k ℚ, Model F c Q := by
  let f : Params k ℚ →+* Functions k K :=
    (algebraMap _ _).comp (MvPolynomial.map (algebraMap ℚ K))
  have hf : Function.Injective f := (IsFractionRing.injective (Params k K) _).comp
    (MvPolynomial.map_injective _ (algebraMap ℚ K).injective)
  let g : Functions k ℚ →+* Functions k K := IsFractionRing.lift hf
  let j := (algebraMap (Functions k K) (Ω k K)).comp g
  let : Algebra (Params k ℚ) (Functions k K) := f.toAlgebra
  let : Algebra (Functions k ℚ) (Functions k K) := g.toAlgebra
  let : Algebra (Params k ℚ) (Ω k K) := (rationalInclusion k K).toAlgebra
  let : Algebra (Functions k ℚ) (Ω k K) := j.toAlgebra
  let : SMul (Params k ℚ) (Functions k K) := Algebra.toSMul
  let : SMul (Params k ℚ) (Functions k ℚ) := Algebra.toSMul
  let : SMul (Params k K) (Functions k K) := Algebra.toSMul
  let : SMul (Functions k K) (Ω k K) := Algebra.toSMul
  let : SMul (Functions k ℚ) (Ω k K) := Algebra.toSMul
  let : SMul (Params k ℚ) (Ω k K) := Algebra.toSMul
  have : IsScalarTower (Params k ℚ) (Params k K) (Functions k K) :=
    IsScalarTower.of_algebraMap_eq (R := Params k ℚ) (S := Params k K)
      (A := Functions k K) fun _ => rfl
  have : IsScalarTower (Params k ℚ) (Functions k ℚ) (Functions k K) :=
    IsScalarTower.of_algebraMap_eq fun a =>
      (IsFractionRing.lift_algebraMap (K := Functions k ℚ) hf a).symm
  have : IsScalarTower (Functions k ℚ) (Functions k K) (Ω k K) :=
    IsScalarTower.of_algebraMap_eq (R := Functions k ℚ) (S := Functions k K) (A := Ω k K) fun _ => rfl
  have : IsScalarTower (Params k ℚ) (Functions k ℚ) (Ω k K) :=
    IsScalarTower.of_algebraMap_eq fun a => congrArg (algebraMap (Functions k K) (Ω k K))
      (IsFractionRing.lift_algebraMap (K := Functions k ℚ) hf a).symm
  have : IsScalarTower ℚ (Params k ℚ) (Ω k K) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : FaithfulSMul (Params k ℚ) (Ω k K) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      ((algebraMap (Functions k K) (Ω k K)).injective.comp hf)
  have : Algebra.IsAlgebraic (Functions k ℚ) (Functions k K) :=
    isAlgebraic_of_isFractionRing (Params k ℚ) (Params k K) _ _
  have ha : Algebra.IsAlgebraic (Functions k ℚ) (Ω k K) :=
    Algebra.IsAlgebraic.trans _ (Functions k K) _
  have : Normal (Functions k ℚ) (Ω k K) := { toIsAlgebraic := ha, splits' := fun _ => IsAlgClosed.splits _ }
  have : IsGalois (Functions k ℚ) (Ω k K) := {}
  have he : point k (Ω k K) = indets k K := by
    funext i
    change inclusion k K ((MvPolynomial.map (algebraMap ℚ K)) (MvPolynomial.X i)) = _
    rw [MvPolynomial.map_X]
    rfl
  let : Fintype (Tuples F (point k (Ω k K))) := he.symm ▸
    (inferInstance : Fintype (Tuples F (indets k K)))
  obtain ⟨Q,hq⟩ := rational_product (L := Ω k K) hm c
  have hsp := fun z y => trace_specialization hm hq (z := z) (y := y)
  have hq' : Q.map (rationalInclusion k K) = product F (indets k K) c := by
    exact hq.trans (product_congr he c)
  have hej : (generic Q).map j = product F (indets k K) c := by
    rw [generic,Polynomial.map_map]
    exact (congrArg (fun f => Q.map f)
      (IsScalarTower.algebraMap_eq (Params k ℚ) (Functions k ℚ) (Ω k K)).symm).trans hq'
  refine ⟨Q,?_,?_,?_,hsp,⟨inferInstance,hq'⟩⟩
  · apply (FaithfulSMul.algebraMap_injective (Params k ℚ) (Ω k K)).monic_map_iff.mpr
    rw [show algebraMap (Params k ℚ) (Ω k K) = rationalInclusion k K from rfl,hq']
    exact product_monic _
  · rw [← separable_map j,hej]
    exact product_separable hi
  intro y hy
  have hr := hy.map (f := j)
  rw [hej] at hr
  exact product_no_root hn hi (g y) hr

theorem trace_model {F : Family k K} (hm : F.Monic)
    (hn : ∀ y, ¬ (generic F).IsRoot y) (b : Basis (Fin (finrank ℚ K)) ℚ K) :
    ∃ t : ℕ, t ≤ Labels.bound (F.natDegree ^ finrank ℚ K) (finrank ℚ K) ∧
      ∃ Q : Family k ℚ, Model F (curve b t) Q := by
  obtain ⟨hc,hf⟩ := tuples_card hm (indets k K)
  let := Fintype.ofFinite (Tuples F (indets k K))
  obtain ⟨t,ht,hi⟩ := separate b (fun x : Tuples F (indets k K) => x.val) Subtype.val_injective
  rw [Nat.card_eq_fintype_card] at hc
  have hpow := Nat.pow_le_pow_left hc 2
  exact ⟨t,ht.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hpow) (Nat.mul_le_mul_right _ hpow)),
    model_of_separated hm hn hi⟩

end RPH.Conjugate
