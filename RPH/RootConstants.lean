module

public import RPH.RootPresentation
public import Mathlib.FieldTheory.Galois.Infinite

@[expose] public section


/-! A constant-field presentation of an intermediate root. Use an
algebraic closure of the intermediate field to compare all embeddings.
The input rational variables become elements of that field, while new
indeterminates record the resulting identity. -/
noncomputable section
open MvPolynomial IntermediateField RPH.Constants
open scoped Classical
namespace RPH.Presentation
variable {k : ℕ} {E C L A : Type} [Field E] [Field C] [Field L] [Field A]
  [Algebra E C] [Algebra.IsAlgebraic E C]

theorem algebraic (u : Functions k E →+* L) [Algebra L (Functions k C)]
    (he : (algebraMap L (Functions k C)).comp u = changeField k (algebraMap E C)) :
    Algebra.IsAlgebraic L (Functions k C) := by
  have hp (p : Params k C) : IsAlgebraic L (pol p) := by
    have hX (i : Fin k) : IsAlgebraic L (pol (X i : Params k C)) := by
      have h := DFunLike.congr_fun he (pol (X i))
      rw [RingHom.comp_apply,change_pol,map_X] at h
      rw [← h]
      exact isAlgebraic_algebraMap _
    induction p using MvPolynomial.induction_on with
    | C x =>
      let f := u.comp (algebraMap E _)
      have hf : (algebraMap L (Functions k C)).comp f =
          (algebraMap C _).comp (algebraMap E C) := by
        rw [show f = u.comp (algebraMap E _) from rfl,← RingHom.comp_assoc,he]
        exact RingHom.ext fun _ => change_scalar _ _
      exact (Algebra.IsAlgebraic.isAlgebraic (R := E) x).ringHom_of_comp_eq f
        (algebraMap C (Functions k C)) f.injective hf
    | add p q h h' =>
      rw [pol,map_add]
      exact h.add h'
    | mul_X p i h =>
      rw [pol,map_mul]
      exact h.mul (hX i)
  constructor
  intro x
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective (Params k C) x
  exact mem_algebraicClosure_iff.mp (div_mem (mem_algebraicClosure_iff.mpr (hp p))
    (mem_algebraicClosure_iff.mpr (hp q)))

theorem restrict_constants [IsAlgClosed C] (ι j : C →+* A)
    (h : ι.comp (algebraMap E C) = j.comp (algebraMap E C)) :
    ∃ τ : C →+* C, ∀ a : C, ι (τ a) = j a := by
  let : Algebra C A := ι.toAlgebra
  have hr (a : C) : ∃ b, ι b = j a := by
    have ha : IsAlgebraic C (j a) :=
      (Algebra.IsAlgebraic.isAlgebraic (R := E) a).ringHom_of_comp_eq
        (algebraMap E C) j (algebraMap E C).injective h
    let : FiniteDimensional C C⟮j a⟯ := adjoin.finiteDimensional ha.isIntegral
    have h' : j a ∈ C⟮j a⟯ := mem_adjoin_simple_self _ _
    rw [eq_bot_of_isAlgClosed_of_isAlgebraic C⟮j a⟯,mem_bot] at h'
    exact h'
  choose τ hτ using hr
  exact ⟨{ toFun := τ
           map_one' := ι.injective (by simp [hτ])
           map_zero' := ι.injective (by simp [hτ])
           map_add' := fun _ _ => ι.injective (by simp [hτ])
           map_mul' := fun _ _ => ι.injective (by simp [hτ]) },hτ⟩

omit [Algebra.IsAlgebraic E C] in
theorem equivariance (u : Functions k E →+* L) [Algebra L (Functions k C)]
    (he : (algebraMap L (Functions k C)).comp u = changeField k (algebraMap E C))
    [Algebra L A] (j : Functions k C →ₐ[L] A) (σ : A ≃ₐ[L] A) (τ : C →+* C)
    (hτ : ∀ c, j (algebraMap C _ (τ c)) = σ (j (algebraMap C _ c)))
    (x : Functions k C) : j (changeField k τ x) = σ (j x) := by
  have h (p : Params k C) : j (changeField k τ (pol p)) = σ (j (pol p)) := by
    have hx (i : Fin k) : j (changeField k τ (pol (X i))) =
        σ (j (pol (X i))) := by
      rw [change_pol,map_X]
      have eq := DFunLike.congr_fun he (pol (X i))
      rw [RingHom.comp_apply,change_pol,map_X] at eq
      rw [← eq,j.commutes,σ.commutes]
    induction p using MvPolynomial.induction_on with
    | C a =>
      change j (changeField k τ (algebraMap C _ a)) = _
      rw [change_scalar]
      exact hτ a
    | add p q hp hq => simp only [pol,map_add] at *; rw [hp,hq]
    | mul_X p i hp => simp only [pol,map_mul] at *; rw [hp,hx i]
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective (Params k C) x
  change j (changeField k τ (pol p / pol q)) = σ (j (pol p / pol q))
  simp only [map_div₀,h]

theorem fixed_presentation [CharZero L] [IsAlgClosed C] (u : Functions k E →+* L)
    [Algebra L (Functions k C)]
    (he : (algebraMap L (Functions k C)).comp u = changeField k (algebraMap E C))
    (x : L) :
    ∃ (ι : C →+* AlgebraicClosure L) (w : Functions k L),
      ι.comp (algebraMap E C) =
        (algebraMap L (AlgebraicClosure L)).comp (u.comp (algebraMap E _)) ∧
      changeField k ι (algebraMap L (Functions k C) x) =
        changeField k (algebraMap L (AlgebraicClosure L)) w := by
  let A := AlgebraicClosure L
  let : Algebra.IsAlgebraic L (Functions k C) := algebraic u he
  let j : Functions k C →ₐ[L] A := IsAlgClosed.lift
  let ι : C →+* A := j.toRingHom.comp (algebraMap C (Functions k C))
  let b := algebraMap L A
  have hi : ι.comp (algebraMap E C) = b.comp (u.comp (algebraMap E _)) := by
    apply RingHom.ext
    intro a
    have h := DFunLike.congr_fun he (algebraMap E _ a)
    rw [RingHom.comp_apply,change_scalar] at h
    change j (algebraMap C _ (algebraMap E C a)) =
      algebraMap L A (u (algebraMap E _ a))
    rw [← h,j.commutes]
  obtain ⟨p,q,hq,hp,hpq⟩ := canonical (algebraMap L (Functions k C) x)
  have hs (σ : A ≃ₐ[L] A) : ∃ τ : C →+* C,
      (∀ a, ι (τ a) = σ (ι a)) ∧ MvPolynomial.map τ p = p ∧ MvPolynomial.map τ q = q := by
    obtain ⟨τ,hτ⟩ := restrict_constants (E := E) ι (σ.toRingHom.comp ι) (by
      apply RingHom.ext
      intro a
      change ι (algebraMap E C a) = σ (ι (algebraMap E C a))
      rw [show ι (algebraMap E C a) = algebraMap L A (u (algebraMap E _ a)) from
        DFunLike.congr_fun hi a,σ.commutes])
    have hr := equivariance u he j σ τ hτ (algebraMap L (Functions k C) x)
    rw [j.commutes,σ.commutes] at hr
    exact ⟨τ,hτ,hpq τ (j.injective (hr.trans (j.commutes _).symm))⟩
  have ha (r : Params k C) (h : r = p ∨ r = q) (m : Fin k →₀ ℕ) :
      (MvPolynomial.map ι r).coeff m ∈ b.range := by
    rw [coeff_map]
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    obtain ⟨τ,hτ,hp',hq'⟩ := hs σ
    have hr : MvPolynomial.map τ r = r := by rcases h with rfl|rfl <;> assumption
    rw [← hτ,← coeff_map,hr]
  have hq' := MvPolynomial.map_injective ι ι.injective |>.ne hq
  rw [map_zero] at hq'
  have ht := congrArg (changeField k ι) hp
  rw [_root_.map_mul, change_pol,change_pol] at ht
  obtain ⟨w,hw⟩ := unmap_fraction b hq' ht (ha _ (Or.inl rfl)) (ha _ (Or.inr rfl))
  exact ⟨ι,w,hi,hw.symm⟩

end RPH.Presentation
