module

public import RPH.ConjugateRoots

@[expose] public section


/-! Composition of conjugate sums as a monic polynomial.  Separation is needed
for the root obstruction, whereas the symmetry holds for arbitrary weights. -/
noncomputable section
open Polynomial Module
open scoped Classical
namespace RPH.Conjugate
variable {k : ℕ} {K L : Type} [Field K] [NumberField K] [Field L] [CharZero L]
variable {F : Family k K} {w : Fin k → L}

def product (F : Family k K) (w : Fin k → L) (c : K) [Fintype (Tuples F w)] : L[X] :=
  ∏ x : Tuples F w, (X - C (value c x.val))

theorem product_monic [Fintype (Tuples F w)] (c : K) : (product F w c).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem product_separable [Fintype (Tuples F w)] {c : K}
    (hi : Function.Injective (fun x : Tuples F w => value c x.val)) :
    (product F w c).Separable :=
  separable_prod_X_sub_C_iff'.mpr fun _ _ _ _ h => hi h

theorem product_root [Fintype (Tuples F w)] (c : K) (y : L) :
    (product F w c).IsRoot y ↔ ∃ x : Tuples F w, y = value c x.val := by
  simp [IsRoot,product,eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero]

theorem product_fixed [Fintype (Tuples F w)] (c : K)
    (τ : L ≃ₐ[ℚ] L) (hw : ∀ i, τ (w i) = w i) :
    (product F w c).map τ.toRingHom = product F w c := by
  let f (x : Tuples F w) : Tuples F w := ⟨_,transport x.property τ hw⟩
  have hi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    funext σ
    have h' := congrArg (fun z : Tuples F w => z.val (permute τ σ)) h
    change τ (x.val _) = τ (y.val _) at h'
    simpa only [Equiv.symm_apply_apply] using τ.injective h'
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
  unfold product
  rw [Polynomial.map_prod]
  apply Finset.prod_equiv e (fun _ => by simp)
  intro x _
  rw [Polynomial.map_sub,map_X,map_C]
  exact congrArg (fun y => X - C y) (transport_value x.val τ c).symm

theorem product_no_root [Fintype (Tuples F (indets k K))]
    (h : ∀ y, ¬ (generic F).IsRoot y) {c : K}
    (hi : Function.Injective (fun x : Tuples F (indets k K) => value c x.val))
    (y : Functions k K) :
    ¬ (product F (indets k K) c).IsRoot (algebraMap (Functions k K) _ y) := by
  intro hy
  obtain ⟨x,hx⟩ := (product_root _ _).mp hy
  exact generic_no_sum h hi x ⟨y,hx⟩

end RPH.Conjugate
