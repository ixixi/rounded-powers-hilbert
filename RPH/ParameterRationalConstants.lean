module

public import RPH.ParameterRationalField

@[expose] public section


/-! The larger function field is the compositum of the rational
function field of the closure with the number field. -/
noncomputable section
open Module MvPolynomial RPH.Parameters
open scoped Classical
namespace RPH.ParameterRational

variable {ι : Type}

theorem compositum (K : Type) [Field K] [CharZero K] (x : ℕ → ι → ℚ)
    [(equations x).IsPrime] [(equations (rows K x)).IsPrime] :
    (const (rows K x)).fieldRange ⊔ (embed K x).fieldRange = ⊤ := by
  let T := (const (rows K x)).fieldRange ⊔ (embed K x).fieldRange
  have hc (a : K) : const (rows K x) a ∈ T :=
    (le_sup_left : (const (rows K x)).fieldRange ≤ T) ⟨a,rfl⟩
  have hv (i : ι) : q (rows K x) (X i) ∈ T :=
    (le_sup_right : (embed K x).fieldRange ≤ T) ⟨_,embed_var K x i⟩
  have hp (P : MvPolynomial ι K) : q (rows K x) P ∈ T := by
    induction P using MvPolynomial.induction_on with
    | C a => exact hc a
    | add P Q hP hQ => rw [map_add];exact add_mem hP hQ
    | mul_X P i hP => rw [map_mul];exact mul_mem hP (hv i)
  apply top_unique
  intro z _
  obtain ⟨P,Q,_,rfl⟩ := fraction _ z
  exact div_mem (hp P) (hp Q)

theorem finite_compositum {K D L : Type} [Field K] [NumberField K]
    [Field D] [Field L] [Algebra D L] (ρ : K →+* L)
    (h : ρ.fieldRange ⊔ (algebraMap D L).fieldRange = ⊤) :
    FiniteDimensional D L := by
  let _ : CharZero L := by
    constructor
    intro i j he
    exact Nat.cast_injective (R := K) (ρ.injective (by simpa only [map_natCast] using he))
  let _ : CharZero D := by
    constructor
    intro i j he
    exact Nat.cast_injective (R := L) (by
      simpa only [map_natCast] using congrArg (algebraMap D L) he)
  let b := Module.finBasis ℚ K
  let U := Set.range (ρ ∘ b)
  let T := IntermediateField.adjoin D U
  have he : ρ.comp (algebraMap ℚ K) = (algebraMap D L).comp (algebraMap ℚ D) :=
    Subsingleton.elim _ _
  have hρ (a : K) : ρ a ∈ T := by
    rw [← b.sum_repr a,map_sum]
    apply sum_mem
    intro i _
    rw [Algebra.smul_def,map_mul]
    refine mul_mem ?_ (IntermediateField.subset_adjoin D U ⟨i,rfl⟩)
    rw [← RingHom.comp_apply,he,RingHom.comp_apply]
    exact T.algebraMap_mem _
  have ht : T = ⊤ := by
    have hh : (⊤ : Subfield L) ≤ T.toSubfield := by
      rw [← h]
      apply sup_le
      · rintro _ ⟨a,rfl⟩
        exact hρ a
      · rintro _ ⟨a,rfl⟩
        exact T.algebraMap_mem a
    exact top_unique (fun _ _ => hh trivial)
  have hf : Finite U := (Set.finite_range _).to_subtype
  have hfin : FiniteDimensional D T := by
    apply IntermediateField.finiteDimensional_adjoin
    rintro _ ⟨i,rfl⟩
    exact ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (b i)).ringHom_of_comp_eq
      (algebraMap ℚ D) ρ (algebraMap ℚ D).injective (Subsingleton.elim _ _)).isIntegral
  rw [ht] at hfin
  exact Module.Finite.of_surjective (IntermediateField.topEquiv (F := D) (E := L)).toLinearMap
    IntermediateField.topEquiv.surjective

theorem finite_extension (K : Type) [Field K] [NumberField K] (x : ℕ → ι → ℚ)
    [(equations x).IsPrime] [(equations (rows K x)).IsPrime] :
    let _ := (embed K x).toAlgebra
    FiniteDimensional (Func x) (Func (rows K x)) := by
  intro _
  exact finite_compositum (const (rows K x)) (compositum K x)

end RPH.ParameterRational
