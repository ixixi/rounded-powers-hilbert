module

public import RPH.RegularField
public import RPH.RegularTest
public import RPH.FreeClosureAll

@[expose] public section


/-! The three power-sum maps over arbitrary characteristic-zero constants.
For a prescribed product c the last variable is c divided by the product
of the other ones. The choice of an N-th root of c disappears. -/
noncomputable section
open scoped Classical
open IntermediateField RPH.Constants RPH.GeometricField
namespace RPH.SumFibres
variable {K F : Type} [Field K] [Field F] {s d N : ℕ}

def vars (F : Type) [Field F] (s N : ℕ) (i : Fin s) : Functions s F :=
  pol (MvPolynomial.X i) ^ N

def fixed (s N : ℕ) (c : F) : Fin s ⊕ Unit → Functions s F :=
  Sum.elim (vars F s N) (fun _ => algebraMap F (Functions s F) c / ∏ i, vars F s N i)

def moments {ι : Type} [Fintype ι] (d : ℕ) (x : ι → Functions s F) (i : Fin d) :=
  ∑ j, x j ^ (i.val + 1)

def paired (F : Type) [Field F] (s d N : ℕ) (i : Fin d) :=
  ∑ j, ((vars F s N j) ^ (i.val+1) + ((vars F s N j)⁻¹) ^ (i.val+1))

def Good (Y : Fin d → Functions s F) : Prop :=
  AlgebraicIndependent F Y ∧
    IsDomain (GeometricRing (adjoin F (Set.range Y)) (Functions s F))

theorem transfer [Countable K] [CharZero F] (ρ : K →+* F) (σ : K →+* ℂ)
    (Y : Fin d → Functions s K) (h : RegularMap (fun i => changeField s σ (Y i))) :
    Good (fun i => changeField s ρ (Y i)) := by
  obtain ⟨hi,hc⟩ := RegularConstants.regular_up ρ σ Y h
  exact ⟨hi,(generic_iff _).mpr ((subfield _).mpr hc)⟩

theorem map_vars (ρ : K →+* F) (i : Fin s) :
    changeField s ρ (vars K s N i) = vars F s N i := by
  rw [vars,map_pow,change_pol,MvPolynomial.map_X]; rfl

theorem map_fixed (ρ : K →+* F) (c : K) (i : Fin s ⊕ Unit) :
    changeField s ρ (fixed s N c i) = fixed s N (ρ c) i := by
  cases i with
  | inl i => exact map_vars _ _
  | inr i => simp only [fixed,Sum.elim_inr,map_div₀,change_scalar,map_prod,map_vars]

theorem map_free (ρ : K →+* F) :
    (fun i => changeField s ρ (moments d (vars K s N) i)) =
      moments d (vars F s N) := by
  funext i
  simp only [moments,map_sum,map_pow,map_vars]

theorem map_product (ρ : K →+* F) (c : K) :
    (fun i => changeField s ρ (moments d (fixed s N c) i)) =
      moments d (fixed s N (ρ c)) := by
  funext i
  simp only [moments,map_sum,map_pow,map_fixed]

theorem map_pair (ρ : K →+* F) :
    (fun i => changeField s ρ (paired K s d N i)) = paired F s d N := by
  funext i
  simp only [paired,map_sum,map_add,map_pow,map_inv₀,map_vars]

theorem coefficient [CharZero F] (c : F) :
    ∃ (B : IntermediateField ℚ F) (_ : Countable B) (_ : B →+* ℂ), c ∈ B := by
  let B := adjoin ℚ ({c} : Set F)
  have : Countable B := by
    simpa [B] using RegularConstants.countable_coeff (K := ℚ) ({c} : Finset F)
  obtain ⟨σ,_⟩ := GenericFields.extend (algebraMap ℚ B) (algebraMap ℚ ℂ)
  exact ⟨B,this,σ,subset_adjoin _ _ rfl⟩

variable (F : Type) [Field F] [CharZero F]

theorem free (hd : d < s) (hn : 0 < N) : Good (moments d (vars F s N)) := by
  rw [← map_free (algebraMap ℚ F)]
  apply transfer _ (algebraMap ℚ ℂ)
  rw [map_free]
  exact FreeClosure.regular hd hn

theorem product (hd : d < s) (hn : 0 < N) (c : F) (hc : c ≠ 0) :
    Good (moments d (fixed s N c)) := by
  obtain ⟨B,_,σ,h⟩ := coefficient c
  let a : B := ⟨c,h⟩
  have he : B.val.toRingHom a = c := rfl
  rw [← he,← map_product]
  apply transfer _ σ
  rw [map_product]
  apply FreeClosure.regular_product hd hn
  exact (map_ne_zero_iff σ σ.injective).mpr (fun h => hc (he.symm.trans
    ((congrArg B.val.toRingHom h).trans (map_zero _))))

theorem pair (hd : d < s) (hn : 0 < N) : Good (paired F s d N) := by
  rw [← map_pair (algebraMap ℚ F)]
  apply transfer _ (algebraMap ℚ ℂ)
  rw [map_pair]
  exact FreeClosure.regular_pair hd hn

end RPH.SumFibres

