module

public import RPH.BaseModelScalar
public import RPH.ModelHeightDivisorApply

@[expose] public section


/-! Local coordinates on the parameter model and compatibility of the
map of stalks with the prescribed inclusion of function fields. -/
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

namespace Base
open RPH.ProjectiveLine

theorem infinity (hβ : B.Compatible β) (y : B.X) (j : I) :
    ∃ p : E, Infinity (fromStalk β y).range (x j) p := by
  let q := B.q j
  have eq : B.fieldPoint ≫ q = atValue (x j) ≫ RPH.ProjectiveLine.chart := by
    unfold q
    rw [fieldPoint,Category.assoc,B.hq,← Category.assoc,atValue_map,B.hu]
  obtain ⟨h,he⟩ := composite_value B.fieldPoint q openZero coordZero eq (coordinate_value _)
  rcases cover_coordinates (q y) with hy|hy
  · have : Nonempty (q ⁻¹ᵁ openZero) := ⟨⟨y,hy⟩⟩
    refine ⟨1,Or.inl ⟨rfl,B.X.presheaf.germ (q ⁻¹ᵁ openZero) y hy (q.app openZero coordZero),?_⟩⟩
    rw [fromStalk_germ β hy]
    exact (hβ _ h _).trans he
  have : Nonempty (q ⁻¹ᵁ openOne) := ⟨⟨y,hy⟩⟩
  have hg := B.field_mem (q ⁻¹ᵁ openOne)
  let v := B.X.presheaf.germ (q ⁻¹ᵁ openOne) y hy (q.app openOne coordOne)
  refine ⟨fromStalk β y v,Or.inr ⟨?_,v,rfl⟩⟩
  unfold v
  rw [fromStalk_germ β hy,← he,mul_comm]
  have H : inField β (q ⁻¹ᵁ openOne) = scalar (evalAt B.fieldPoint) _ hg :=
    RingHom.ext (hβ _ hg)
  rw [H]
  exact composite_inverse B.fieldPoint q openZero openOne coordZero coordOne h hg
    (coord_inverse _ h hg)

def constants (B : Base ρ x) (y : B.X) : K →+* O y :=
  (B.X.presheaf.germ ⊤ y trivial).hom.comp
    (B.π.appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom)

theorem constants_eq (hβ : B.Compatible β) (y : B.X) (z : K) :
    fromStalk β y (B.constants y z) = ρ z := by
  change fromStalk β y (B.X.presheaf.germ ⊤ y trivial _) = _
  have : Nonempty (⊤ : B.X.Opens) := ⟨⟨y,trivial⟩⟩
  rw [fromStalk_germ β (U := ⊤) (y := y) trivial]
  exact (hβ ⊤ trivial _).trans (scalar_integer B.π ρ B.fieldPoint_over z)

end Base

variable [NumberField K] {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {η : Ω} {V : Cover f P ρ η}
    {σ : V.X.functionField ≃+* Ω} (τ : OverBase V B)
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))

theorem OverBase.stalk_proj (hβ : B.Compatible β) (hσ : Compatible V σ)
    (y : V.X) (r : O (τ.proj y)) :
    fromStalk σ y (τ.proj.stalkMap y r) = κ₀ (fromStalk β (τ.proj y) r) := by
  obtain ⟨U,h,t,rfl⟩ := B.X.presheaf.exists_germ_eq r
  have : Nonempty U := ⟨⟨_,h⟩⟩
  have : Nonempty (τ.proj ⁻¹ᵁ U) := ⟨⟨y,h⟩⟩
  rw [τ.proj.germ_stalkMap_apply U y h t,fromStalk_germ β h,fromStalk_germ σ (U := τ.proj ⁻¹ᵁ U) (y := y) h]
  exact (hσ (τ.proj ⁻¹ᵁ U) (Cover.field_mem _) _).trans ((τ.scalar_proj U t _).trans
    (congrArg κ₀ (hβ U (B.field_mem U) t).symm))

theorem OverBase.infinity (hβ : B.Compatible β) (hσ : Compatible V σ)
    (y : V.X) {t p : E} (h : Infinity (fromStalk β (τ.proj y)).range t p) :
    Infinity (fromStalk σ y).range (κ₀ t) (κ₀ p) := by
  rcases h with ⟨rfl,r,rfl⟩|⟨he,r,rfl⟩
  · exact Or.inl ⟨map_one _,_,τ.stalk_proj hβ hσ y r⟩
  exact Or.inr ⟨by rw [← map_mul,he,map_one],_,τ.stalk_proj hβ hσ y r⟩

end RPH.ModelHeight
