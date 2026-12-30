module

public import RPH.PoleStepStalk
public import RPH.PoleStepSpread

@[expose] public section


/-! The reduced denominator gives a Cartier divisor on the covering
variety. Its arithmetic extension is Cartier near the generic fibre. -/
noncomputable section
open Filter Topology NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.ModelHeight.Fibre RPH.Projection RPH.Laurent RPH.LogForm
open RPH.DivisorOrder RPH.Series
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

namespace Pole
open scoped nonZeroDivisors

theorem principal_near {Y : Scheme.{0}} [IsLocallyNoetherian Y]
    (A : Y.IdealSheafData) (y : Y) (z : O y) (hz : z ∈ (O y)⁰)
    (he : idealAt A y = Ideal.span {z}) :
    ∃ (U : Y.affineOpens) (_ : y ∈ U.1) (d : Γ(Y,U.1)),
      d ∈ (Γ(Y,U.1))⁰ ∧ A.ideal U = Ideal.span {d} := by
  obtain ⟨U,ha,hy,_⟩ := exists_isAffineOpen_mem_and_subset (X := Y) (U := ⊤)
    (x := y) trivial
  let V : Y.affineOpens := ⟨U,ha⟩
  let x : U := ⟨y,hy⟩
  let _ := Y.presheaf.algebra_section_stalk x
  have := ha.isLocalization_stalk x
  have : IsNoetherianRing Γ(Y,U) := IsLocallyNoetherian.component_noetherian V
  rw [ideal_on_affine A V hy] at he
  obtain ⟨s,d,_,hd⟩ := spread (ha.primeIdealOf x).asIdeal.primeCompl (A.ideal V) z hz he
  have hs : y ∈ Y.basicOpen s.val :=
    (Y.mem_basicOpen s.val y hy).mpr (IsLocalization.map_units (O y) s)
  have := ha.isLocalization_basicOpen s.val
  obtain ⟨hn,he'⟩ := hd Γ(Y,Y.basicOpen s.val)
  refine ⟨Y.affineBasicOpen (U := V) s.val,hs,_,hn,?_⟩
  rw [← A.map_ideal_basicOpen V s.val]
  exact he'

attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper Family.ft
variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    {σ : V.X.functionField ≃+* Ω}

theorem cartier (hσ : Compatible V σ) (hreg : RegularFactorial) :
    IsEffectiveCartier (sheaf V.fieldPoint η) := by
  have := LocallyOfFiniteType.isLocallyNoetherian V.π
  intro x
  have := (regular_stalk V hreg x).1
  have := hreg (O x)
  obtain ⟨d,hd,he⟩ := principal (fromStalk σ x) (fraction_stalk σ x) η
  exact principal_near _ x d (mem_nonZeroDivisors_of_ne_zero hd) ((generic_stalk hσ x).trans he)

theorem model_near (hσ : Compatible V σ) (hreg : RegularFactorial)
    (N : Arithmetic V.π) (x : V.X) :
    ∃ (U : N.Y.affineOpens) (_ : N.j x ∈ U.1) (d : Γ(N.Y,U.1)),
      d ∈ (Γ(N.Y,U.1))⁰ ∧
      (sheaf (V.fieldPoint ≫ N.j) η).ideal U = Ideal.span {d} := by
  have := N.proper
  have := LocallyOfFiniteType.isLocallyNoetherian N.base
  have := (regular_stalk V hreg x).1
  have := hreg (O x)
  obtain ⟨d,hd,he⟩ := principal (fromStalk σ x) (fraction_stalk σ x) η
  obtain ⟨hi,hs⟩ := model_bijective N x
  let g := (N.j.stalkMap x).hom
  obtain ⟨z,hz⟩ := hs d
  have hn : z ∈ (O (N.j x))⁰ := by
    rw [mem_nonZeroDivisors_iff_left]
    intro a ha
    apply hi
    rw [map_zero]
    have eq := congrArg g ha
    rw [map_mul,map_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_left (hz.symm ▸ hd)
  apply principal_near _ _ z hn
  rw [model_stalk hσ]
  refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
  · rintro a ⟨b,hb⟩
    have hm : g a ∈ den (fromStalk σ x) η := ⟨g b,hb⟩
    rw [he,Ideal.mem_span_singleton] at hm
    obtain ⟨c,hc⟩ := hm
    obtain ⟨u,rfl⟩ := hs c
    exact Ideal.mem_span_singleton.mpr ⟨u,hi (by rw [map_mul,hz]; exact hc)⟩
  have hm : d ∈ den (fromStalk σ x) η := by rw [he]; exact Ideal.subset_span rfl
  obtain ⟨b,hb⟩ := hm
  obtain ⟨u,rfl⟩ := hs b
  refine ⟨u,?_⟩
  change fromStalk σ x (g z) * η = fromStalk σ x (g u)
  exact (congrArg (fun a => fromStalk σ x a * η) hz).trans hb

end Pole
end RPH.ModelHeight
