module

public import RPH.PoleStepHeight

@[expose] public section


/-! Each local denominator has regular product with the given function.
Evaluate that identity at lifts, using the very same arithmetic centre. -/
noncomputable section
open Filter Topology NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.ModelHeight.Fibre RPH.Projection RPH.Laurent RPH.LogForm
open RPH.DivisorOrder RPH.Series
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

namespace Pole
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper Family.ft
variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    {σ : V.X.functionField ≃+* Ω}
variable (N : Arithmetic V.π)
local notation "𝓘ξ" => sheaf (V.fieldPoint ≫ N.j) η

theorem field_app (hσ : Compatible V σ) (U : N.Y.Opens) (h : supp (V.fieldPoint ≫ N.j) ∈ U)
    [Nonempty (N.j ⁻¹ᵁ U)] (r : Γ(N.Y,U)) :
    scalar (evalAt (V.fieldPoint ≫ N.j)) U h r = inField σ _ (N.j.app U r) := by
  change Scheme.stalkClosedPointTo (V.fieldPoint ≫ N.j) _ = _
  rw [Scheme.stalkClosedPointTo_comp]
  exact (congrArg (evalAt V.fieldPoint)
    (N.j.germ_stalkMap_apply U (supp V.fieldPoint) h r)).trans
      (hσ _ h (N.j.app U r)).symm

theorem centre_app {x : Pt V.π K} {v : FinitePlace K}
    {y : sp (Ov v.maximalIdeal) ⟶ N.Y} (hy : N.Extends x v y)
    (U : N.Y.Opens) (h : supp y ∈ U) (b : Γ(N.Y,U)) :
    centreEval hy (N.Y.presheaf.germ U _ h b) =
      scalar (evalAt x.val) (N.j ⁻¹ᵁ U)
        ((specializes hy).mem_open U.isOpen h) (N.j.app U b) :=
  (centre_germ hy U h b).trans (congrArg (evalAt x.val)
    (N.j.germ_stalkMap_apply U _ _ b))

open scoped nonZeroDivisors

def CartierAt {Y : Scheme.{0}} (A : Y.IdealSheafData) (y : Y) : Prop :=
  ∃ (U : Y.affineOpens) (_ : y ∈ U.1) (d : Γ(Y,U.1)), d ∈ (Γ(Y,U.1))⁰ ∧
    A.ideal U = Ideal.span {d}

theorem good_model (hσ : Compatible V σ) (hreg : RegularFactorial) :
    ∃ F : Finset (FinitePlace K), ∀ v ∉ F,
      ∀ (x : Pt V.π K) (y : sp (Ov v.maximalIdeal) ⟶ N.Y),
        N.Extends x v y → CartierAt 𝓘ξ (supp y) := by
  let W := {z : N.Y | CartierAt 𝓘ξ z}
  have hW : IsOpen W := isOpen_iff_forall_mem_open.mpr (by
    rintro z ⟨U,hz,d,hd,h⟩
    exact ⟨U.1,fun _ hu => ⟨U,hu,d,hd,h⟩,U.1.isOpen,hz⟩)
  obtain ⟨F,hF⟩ := N.good_centres Set.univ W isOpen_univ hW
    (fun z _ => model_near hσ hreg N z)
  exact ⟨F,fun v hv x y hy => hF v hv x y hy trivial⟩

theorem times_size (hσ : Compatible V σ) (r : V.R) (hr : r ≠ 0) :
    let Z := V.localize r hr
    ∀ (u : Z.R →ₐ[K] K) (v : FinitePlace K) (y : sp (Ov v.maximalIdeal) ⟶ N.Y)
      (hy : N.Extends (chartPoint Z.i Z.hi u) v y),
      CartierAt 𝓘ξ (supp y) → v (u Z.ξ) * size hy 𝓘ξ ≤ 1 := by
  intro Z u v y hy hc
  obtain ⟨U,hU,d,_,hd⟩ := hc
  let x : Pt V.π K := chartPoint Z.i Z.hi u
  have hx : supp x.val ∈ N.j ⁻¹ᵁ U.1 := (specializes hy).mem_open U.1.isOpen hU
  have : Nonempty (N.j ⁻¹ᵁ U.1) := ⟨⟨_,hx⟩⟩
  have hm : supp (V.fieldPoint ≫ N.j) ∈ U.1 := Cover.field_mem (N.j ⁻¹ᵁ U.1)
  have hd' : d ∈ (𝓘ξ).ideal U := by rw [hd]; exact Ideal.subset_span rfl
  change d ∈ affine (V.fieldPoint ≫ N.j) η U at hd'
  rw [affine,dite_eq_left hm] at hd'
  obtain ⟨a,ha⟩ := hd'
  change scalar (evalAt (V.fieldPoint ≫ N.j)) U.1 hm d * η =
    scalar (evalAt (V.fieldPoint ≫ N.j)) U.1 hm a at ha
  rw [field_app N hσ,field_app N hσ,mul_comm] at ha
  have hI : idealAt 𝓘ξ (supp y) = Ideal.span {N.Y.presheaf.germ _ _ hU d} := by
    rw [ideal_on_affine 𝓘ξ U hU,hd,Ideal.map_span,Set.image_singleton]
  have he : centreEval hy (N.Y.presheaf.germ _ _ hU a) =
      u Z.ξ * centreEval hy (N.Y.presheaf.germ _ _ hU d) := by
    rw [centre_app N hy,centre_app N hy]
    let Q : Z.X.Opens := N.j ⁻¹ᵁ U.1
    have : Nonempty Q := ⟨⟨_,hx⟩⟩
    exact Z.eval_product σ (Cover.compatible_localize r hr hσ) Q (N.j.app U.1 a) (N.j.app U.1 d) ha.symm u hx
  rw [size_eq hy 𝓘ξ _ hI,← map_mul,← he]
  exact integral hy _

end Pole
end RPH.ModelHeight
