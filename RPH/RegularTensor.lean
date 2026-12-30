module

public import RPH.KummerReduction
public import Mathlib.FieldTheory.LinearDisjoint

@[expose] public section


/-! Relative algebraic closedness and the geometric generic field. -/
noncomputable section
open scoped Classical TensorProduct
open IntermediateField
namespace RPH.GeometricField
variable {T L Ω : Type} [Field T] [Field L] [Field Ω] [Algebra T L]
  [Algebra T Ω] [Algebra L Ω] [IsScalarTower T L Ω] [IsGalois L Ω]

def RelClosed (T L : Type) [Field T] [Field L] [Algebra T L] : Prop :=
  ∀ x : L, IsAlgebraic T x → x ∈ Set.range (algebraMap T L)

theorem fixed_scalar (h : RelClosed T L) {x : Ω} (hx : IsAlgebraic T x)
    (he : ∀ σ : Gal(Ω/L), σ x = x) : x ∈ Set.range (algebraMap T Ω) := by
  obtain ⟨y,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr he
  have hy : IsAlgebraic T y :=
    (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom T L Ω) (algebraMap L Ω).injective).mp hx
  obtain ⟨t,rfl⟩ := h y hy
  exact ⟨t,IsScalarTower.algebraMap_apply T L Ω t⟩

theorem relations {ι : Type} {b : ι → L} (h : RelClosed T L) (hb : LinearIndependent T b)
    (s : Finset ι) (a : ι → Ω) (ha : ∀ j, IsAlgebraic T (a j))
    (he : ∑ j ∈ s, a j * algebraMap L Ω (b j) = 0) :
    ∀ i ∈ s, a i = 0 := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    intro i hi
    by_contra h0
    let v (j) := a j / a i
    have hv (j) : IsAlgebraic T (v j) := mem_algebraicClosure_iff.mp
      (div_mem (mem_algebraicClosure_iff.mpr (ha j)) (mem_algebraicClosure_iff.mpr (ha i)))
    have hvi : v i = 1 := div_self h0
    have hz : ∑ j ∈ s, v j * algebraMap L Ω (b j) = 0 := by
      simp only [v,div_mul_eq_mul_div,← Finset.sum_div,he,zero_div]
    have hc : ∀ j ∈ s, ∃ c : T, algebraMap T Ω c = v j := by
      intro j hj
      refine fixed_scalar (L := L) h (hv _) ?_
      intro σ
      by_cases hji : j = i
      · rw [hji,hvi,map_one]
      let w (k) := σ (v k) - v k
      have hw (k) : IsAlgebraic T (w k) :=
        ((hv k).algHom (σ.toAlgHom.restrictScalars T)).sub (hv k)
      have hwz : ∑ k ∈ s.erase i, w k * algebraMap L Ω (b k) = 0 := by
        have hs := congrArg σ hz
        rw [map_sum,map_zero] at hs
        simp only [map_mul,σ.commutes] at hs
        have hsum : ∑ k ∈ s, w k * algebraMap L Ω (b k) = 0 := by
          simp only [w,sub_mul,Finset.sum_sub_distrib,hs,hz,sub_zero]
        rw [← Finset.add_sum_erase _ _ hi,show w i = 0 by simp [w,hvi],
          zero_mul,zero_add] at hsum
        exact hsum
      exact sub_eq_zero.mp (ih _ (Finset.erase_ssubset hi) w hw hwz j
        (Finset.mem_erase.mpr ⟨hji,hj⟩))
    choose! c hcc using hc
    have hrel : ∑ j ∈ s, c j • b j = 0 := by
      apply (algebraMap L Ω).injective
      rw [map_sum,map_zero]
      refine (Finset.sum_congr rfl ?_).trans hz
      intro j hj
      rw [Algebra.smul_def,map_mul,← IsScalarTower.algebraMap_apply,hcc j hj]
    have hci := linearIndependent_iff'.mp hb s c hrel i hi
    have hh := hcc i hi
    rw [hci,map_zero,hvi] at hh
    exact zero_ne_one hh

theorem disjoint (h : RelClosed T L) : (algebraicClosure T Ω).LinearDisjoint L := by
  let b := Module.Free.chooseBasis T L
  apply LinearDisjoint.of_basis_right' b
  rw [linearIndependent_iff']
  intro s a ha i hi
  exact Subtype.ext (relations h b.linearIndependent s (fun j => (a j : Ω))
    (fun j => mem_algebraicClosure_iff.mp (a j).property) ha i hi)


theorem tensor_iff (Ω : Type) [Field Ω] [Algebra T Ω] [Algebra L Ω]
    [IsScalarTower T L Ω] [IsGalois L Ω] :
    IsDomain ((algebraicClosure T Ω) ⊗[T] L) ↔ RelClosed T L := by
  refine ⟨fun hd => ?_,fun h => (disjoint h).isDomain⟩
  let S := algebraicClosure T Ω
  let i := IsScalarTower.toAlgHom T L Ω
  have hfield := Algebra.TensorProduct.isField_of_isAlgebraic T S L (Or.inl inferInstance)
  have h : S.LinearDisjoint i.fieldRange :=
    linearDisjoint_iff'.mpr ((linearDisjoint_iff S L).mp (LinearDisjoint.of_isField hfield))
  intro x hx
  have hm : i x ∈ S ⊓ i.fieldRange :=
    ⟨mem_algebraicClosure_iff.mpr (hx.algHom i), ⟨x,rfl⟩⟩
  rw [h.inf_eq_bot,mem_bot] at hm
  obtain ⟨t,ht⟩ := hm
  exact ⟨t,i.injective ((i.commutes t).trans ht)⟩

theorem generic_iff (S : Type) [Field S] [Algebra T S] [IsAlgClosure T S] [CharZero L] :
    IsDomain (L ⊗[T] S) ↔ RelClosed T L := by
  let Ω := AlgebraicClosure L
  let e := IsAlgClosure.equiv T S (algebraicClosure T Ω)
  exact (Algebra.TensorProduct.comm T L S).toMulEquiv.isDomain_iff.trans
    ((Algebra.TensorProduct.congr e (AlgEquiv.refl : L ≃ₐ[T] L)).toMulEquiv.isDomain_iff.trans
      (tensor_iff Ω))

end RPH.GeometricField
