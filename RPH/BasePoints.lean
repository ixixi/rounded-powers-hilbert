module

public import RPH.BasePointsHeight
public import RPH.BasePullHeight
public import RPH.BaseModel

@[expose] public section


/-! Parameter points on the chosen smooth model. In particular all
specializations on covering charts project to the same points eventually. -/
noncomputable section
open Filter CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.GenericGerms RPH.Parameters RPH.GenericIndependence RPH.Projection
open RPH.GenericLaurent RPH.Laurent RPH.Series
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Base.ring Base.alg Base.ft Base.dom Base.integral Base.op
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral Cover.op
variable {K E I Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {ρ : K →+* E} {x : I → E} {φ : E →+* Sequences K} {m : ℕ → ℕ}

/-- A single choice of model and sequence for all projective embeddings. -/
theorem parameter_points (setup : Setup) (hρ : FiniteParameters ρ)
    (hc : ∀ c, φ (ρ c) = emit K (fun _ => c)) (hs : SmallMap m φ) :
    let _ := ρ.toAlgebra
    ∃ (I : Type) (_ : Fintype I) (x : I → E) (d : ℕ) (u : Fin d → E) (j : Fin d → I)
      (B : Base ρ x) (b : ℕ → B.R →ₐ[K] K), IntermediateField.adjoin K (Set.range x) = ⊤ ∧
      IsTranscendenceBasis K u ∧ (∀ i, u i = x (j i)) ∧
      (Function.Surjective ρ → IsIso B.π) ∧ (∃ e : B.X.functionField ≃+* E, B.Compatible e) ∧
      B.Realizes φ b ∧
      (∀ Z : Set B.X, IsClosed Z → Z ≠ Set.univ →
        ∀ᶠ n in atTop, supp (chartPoint B.i B.hi (b n)).val ∉ Z) ∧
      ∀ (J : Type) [Finite J] (g : B.X ⟶ projectiveSpace J),
        Sublinear m (fun n => ProjectiveCoordinates.height ((chartPoint B.i B.hi (b n)).val ≫ g)) := by
  intro _
  obtain ⟨I,hI,x,d,u,j,B,hx,hu,hj,hB,he⟩ := exists_parameter_model setup ρ hρ
  obtain ⟨b,hb,ha,hg⟩ := B.small_points hc hs
  exact ⟨I,hI,x,d,u,j,B,b,hx,hu,hj,hB,he,hb,ha,hg⟩

namespace OverBase
variable {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {η : Ω} {V : Cover f P ρ η} {B : Base ρ x} (τ : OverBase V B)
    {ψ : Ω →+* Sequences K} {b : ℕ → B.R →ₐ[K] K} {y : ℕ → V.R →ₐ[K] K}
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))

theorem agrees (hb : B.Realizes φ b) (hp : ∀ e, ψ (κ₀ e) = φ e)
    (hy : ∀ r, emit K (fun n => y n r) = ψ (V.ι r)) :
    ∀ᶠ n in atTop, (chartPoint V.i V.hi (y n)).val ≫ τ.proj =
      (chartPoint B.i B.hi (b n)).val := by
  have hv : B.Realizes φ (fun n => (y n).comp τ.map) := τ.projected_sequence hp hy
  filter_upwards [B.unique_eventually hv hb] with n hn
  exact (τ.projected_point _).trans (congrArg (fun q => (chartPoint B.i B.hi q).val) hn)

/-- Apply to the observation map on the Laurent ring. The specified
parameter sequence is fixed before choosing any of these lifts. -/
theorem projected_points (hb : B.Realizes φ b) (hs : SmallMap m φ) (z : ℕ → Fin k → ℤ)
    (hψ : ∀ v, ψ (algebraMap (RingOf E f.s l) Ω v) = observe f φ P z m v) :
    ∃ y : ℕ → V.R →ₐ[K] K, (∀ r, emit K (fun n => y n r) = ψ (V.ι r)) ∧
      (∀ Z : Set V.X, IsClosed Z → Z ≠ Set.univ →
        ∀ᶠ n in atTop, supp (chartPoint V.i V.hi (y n)).val ∉ Z) ∧
      (∀ᶠ n in atTop, (∀ i, y n (V.u i) = ModelHeight.value f P z m n i) ∧
        (chartPoint V.i V.hi (y n)).val ≫ τ.proj = (chartPoint B.i B.hi (b n)).val) ∧
      ∀ (J : Type) [Finite J] (g : B.X ⟶ projectiveSpace J),
        Sublinear m (fun n => ProjectiveCoordinates.height
          ((chartPoint V.i V.hi (y n)).val ≫ τ.proj ≫ g)) := by
  have hp (e : E) : ψ (κ₀ e) = φ e := by rw [RingHom.comp_apply,hψ,observe,eval_constant]
  have hc (c : K) : φ (ρ c) = emit K (fun _ => c) := by
    rw [← B.hc,← hb]
    exact emit_eq.mpr (Eventually.of_forall fun n => (b n).commutes c)
  obtain ⟨y,hy,hn,hv⟩ := affine_points f P z m φ ψ hψ V.ι V.inj
    (fun c => by rw [V.hc,hp,hc]) V.u V.hu
  have he := τ.agrees hb hp hy
  refine ⟨y,hy,?_,hv.and he,?_⟩
  · exact fun Z hZ hne => Model.avoids V.i y hn (algebraMap K K) (IsLocalRing.closedPoint K) Z hZ hne
  · intro J hJ g
    refine Tendsto.congr' ?_ (B.projective_height hb hs g)
    filter_upwards [he] with n h
    rw [← Category.assoc,h]

end OverBase
end RPH.ModelHeight
