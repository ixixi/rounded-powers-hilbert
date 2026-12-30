module

public import RPH.PoleStepIdeal

@[expose] public section


/-! Spread a generator of a principal ideal and its regularity on a
Noetherian scheme. The model itself need not be integral. -/
noncomputable section
open Filter Topology NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.ModelHeight.Fibre RPH.Projection RPH.Laurent RPH.LogForm
open RPH.DivisorOrder RPH.Series
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

namespace Pole
open scoped nonZeroDivisors
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (M : Submonoid R)
    [IsLocalization M A] [IsNoetherianRing R]

theorem clear (I J : Ideal R) (h : ∀ a ∈ I, ∃ s ∈ M, s * a ∈ J) :
    ∃ s : M, ∀ a ∈ I, s.val * a ∈ J := by
  obtain ⟨T,hT⟩ := IsNoetherian.noetherian I
  have hmem (i : T) : i.val ∈ I := by rw [← hT]; exact Submodule.subset_span i.property
  choose s hs he using fun i : T => h i.val (hmem i)
  let t : M := ∏ i : T, (⟨s i,hs i⟩ : M)
  refine ⟨t,?_⟩
  rw [← hT]
  intro a ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    let i : T := ⟨a,ha⟩
    have ht : s i ∣ t.val := by
      unfold t
      rw [Submonoid.coe_finsetProd]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨u,hu⟩ := ht
    rw [hu,mul_comm (s i),mul_assoc]
    exact J.mul_mem_left _ (he i)
  | zero => simp
  | add _ _ _ _ ha hb => rw [mul_add]; exact J.add_mem ha hb
  | smul r _ _ ha =>
    rw [smul_eq_mul,mul_left_comm]
    exact J.mul_mem_left _ ha

include M in
omit [IsNoetherianRing R] in
theorem keeps_regular {d s : R} (hs : IsUnit (algebraMap R A s))
    (h : ∀ b : R, d*b = 0 → s*b = 0) : algebraMap R A d ∈ A⁰ := by
  rw [mem_nonZeroDivisors_iff_left]
  intro x hx
  obtain ⟨⟨a,t⟩,ha⟩ := IsLocalization.surj M x
  change x * algebraMap R A t = algebraMap R A a at ha
  have h₀ : algebraMap R A (d*a) = algebraMap R A 0 := by
    rw [map_mul,← ha,← mul_assoc,hx,zero_mul,map_zero]
  obtain ⟨u,hu⟩ := (IsLocalization.eq_iff_exists M A).mp h₀
  rw [mul_zero,mul_left_comm] at hu
  have he := congrArg (algebraMap R A) (h _ hu)
  rw [map_mul,map_mul,← ha,map_zero] at he
  exact (mul_right_mem_nonZeroDivisors_eq_zero_iff
    (IsLocalization.map_units A t).mem_nonZeroDivisors).mp
    ((mul_left_mem_nonZeroDivisorsLeft_eq_zero_iff
      (IsLocalization.map_units A u).mem_nonZeroDivisors.1).mp
        ((mul_left_mem_nonZeroDivisorsLeft_eq_zero_iff hs.mem_nonZeroDivisors.1).mp he))

theorem spread (I : Ideal R) (z : A) (hz : z ∈ A⁰)
    (hI : Ideal.map (algebraMap R A) I = Ideal.span {z}) :
    ∃ (s : M) (d : R), d ∈ I ∧ ∀ (B : Type) [CommRing B] [Algebra R B]
      [IsLocalization.Away s.val B], algebraMap R B d ∈ B⁰ ∧
      Ideal.map (algebraMap R B) I = Ideal.span {algebraMap R B d} := by
  have hm : z ∈ Ideal.map (algebraMap R A) I := by rw [hI]; exact Ideal.subset_span rfl
  obtain ⟨⟨⟨d,hd⟩,t⟩,ht⟩ := (IsLocalization.mem_map_algebraMap_iff M A).mp hm
  change z * algebraMap R A t.val = algebraMap R A d at ht
  have hn : algebraMap R A d ∈ A⁰ := ht ▸
    Submonoid.mul_mem _ hz (IsLocalization.map_units A t).mem_nonZeroDivisors
  have he : Ideal.map (algebraMap R A) I = Ideal.map (algebraMap R A) (Ideal.span {d}) := by
    rw [hI,Ideal.map_span,Set.image_singleton,← ht]
    apply le_antisymm
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      exact (Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units A t)).mp (Ideal.subset_span rfl)
    exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  obtain ⟨u,hu⟩ := clear M I (Ideal.span {d}) (fun a ha =>
    (IsLocalization.algebraMap_mem_map_algebraMap_iff M A _ _).mp
      (he ▸ Ideal.mem_map_of_mem (algebraMap R A) ha))
  let J : Ideal R := LinearMap.ker (LinearMap.mul R R d)
  obtain ⟨v,hv⟩ := clear M J ⊥ (by
    intro b hb
    change d*b = 0 at hb
    have he' := (mem_nonZeroDivisors_iff_left.mp hn) (algebraMap R A b)
      (by rw [← map_mul,hb,map_zero])
    obtain ⟨r,hr⟩ := (IsLocalization.eq_iff_exists M A).mp (he'.trans (map_zero _).symm)
    exact ⟨r,r.property,Ideal.mem_bot.mpr (hr.trans (mul_zero _))⟩)
  refine ⟨u*v,d,hd,?_⟩
  intro B _ _ _
  have hunit : IsUnit (algebraMap R B (u.val*v.val)) := IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul] at hunit
  refine ⟨keeps_regular (Submonoid.powers (u*v).val) (isUnit_of_mul_isUnit_right hunit)
    (fun b hb => Ideal.mem_bot.mp (hv b hb)),le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_)
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ hd))⟩
  intro a ha
  rw [Ideal.mem_comap]
  apply (Ideal.unit_mul_mem_iff_mem _ (isUnit_of_mul_isUnit_left hunit)).mp
  rw [← map_mul,Ideal.mem_span_singleton]
  exact map_dvd _ (Ideal.mem_span_singleton.mp (hu a ha))

end Pole
end RPH.ModelHeight
