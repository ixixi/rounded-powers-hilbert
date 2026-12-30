module

public import RPH.BasePullCartier

@[expose] public section


/-! The stalk description of pullback agrees with the canonical
inverse image of ideal sheaves, including scheme multiplicities. -/
noncomputable section
open Filter Topology CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta MvPolynomial
open RPH.Projection RPH.GenericLaurent RPH.Laurent RPH.Series RPH.ModelHeight.Fibre RPH.LogForm
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Base.ring Base.alg Base.ft Base.dom Base.integral Base.op Base.proper Base.sm
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral Cover.op Cover.proper Cover.sm Family.ft
variable {K E Ω I : Type} [Field K] [Field E] [Field Ω] {ρ : K →+* E} {x : I → E}
    {B : Base ρ x} {β : B.X.functionField ≃+* E}

namespace BaseDivisor
variable {X Y : Scheme.{0}}

theorem le_kernel (A : Y.IdealSheafData) (g : X ⟶ Y) [QuasiCompact g] :
    A ≤ g.ker ↔ ∀ z : X, idealAt A (g z) ≤ RingHom.ker (g.stalkMap z).hom := by
  constructor
  · intro h z
    refine iSup₂_le (fun U hz => Ideal.map_le_iff_le_comap.mpr ?_)
    intro r hr
    have he := h U hr
    rw [Scheme.Hom.ker_apply,RingHom.mem_ker] at he
    change g.stalkMap z (Y.presheaf.germ U.1 (g z) hz r) = 0
    rw [g.germ_stalkMap_apply,he,map_zero]
  intro h U r hr
  rw [Scheme.Hom.ker_apply,RingHom.mem_ker]
  apply TopCat.Presheaf.section_ext X.sheaf
  intro z hz
  have hr' : Y.presheaf.germ U.1 (g z) hz r ∈ idealAt A (g z) := by
    rw [ideal_on_affine A U hz]
    exact Ideal.mem_map_of_mem _ hr
  have he : g.stalkMap z (Y.presheaf.germ U.1 _ hz r) = 0 := h z hr'
  exact (g.germ_stalkMap_apply U.1 z hz r).symm.trans (he.trans (map_zero _).symm)

theorem comap_of_stalks (g : X ⟶ Y) [QuasiCompact g]
    (A : Y.IdealSheafData) (D : X.IdealSheafData)
    (h : ∀ y, idealAt D y = Ideal.map (g.stalkMap y).hom (idealAt A (g y))) :
    D = A.comap g := by
  have hiff (T : X.IdealSheafData) : A.comap g ≤ T ↔ D ≤ T := by
    rw [← Scheme.IdealSheafData.le_map_iff_comap_le,Scheme.IdealSheafData.map,le_kernel]
    conv_rhs => rw [← T.ker_subschemeι,le_kernel]
    apply forall_congr'
    intro z
    rw [h,Ideal.map_le_iff_le_comap,RingHom.comap_ker,
      Scheme.Hom.stalkMap_comp]
    rfl
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

end BaseDivisor

variable [NumberField K] {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {η : Ω} {V : Cover f P ρ η}
    {σ : V.X.functionField ≃+* Ω} (τ : OverBase V B)
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))

theorem OverBase.Pullback.eq_comap {τ : OverBase V B}
    {A : B.X.IdealSheafData} {D : V.X.IdealSheafData} (h : τ.Pullback A D) :
    D = A.comap τ.proj := by
  have := τ.proper
  exact BaseDivisor.comap_of_stalks τ.proj _ _ h

end RPH.ModelHeight
