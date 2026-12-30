module

public import RPH.BasePullReach
public import RPH.ModelHeightExact

@[expose] public section


/-! Specialize the common base projection, including charts shrunk
for the two correction sections. In the maximum metric the height
is the projective height of a fixed tuple of parameter functions. -/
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

variable [NumberField K] {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {η : Ω} {V : Cover f P ρ η}
    {σ : V.X.functionField ≃+* Ω} (τ : OverBase V B)
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))

namespace OverBase
open Height RPH.GenericGerms RPH.GenericIndependence RPH.Parameters

theorem projected_point (y : V.R →ₐ[K] K) :
    (chartPoint V.i V.hi y).val ≫ τ.proj = (chartPoint B.i B.hi (y.comp τ.map)).val := by
  simp only [chartPoint,VojtaUse.point,Model.atPoint]
  rw [Category.assoc,τ.restrict,← Category.assoc,spMap,← Spec.map_comp,← CommRingCat.ofHom_comp]
  rfl

variable {ψ : Ω →+* Sequences K} {φ : E →+* Sequences K}
    {y : ℕ → V.R →ₐ[K] K} {m : ℕ → ℕ}

theorem projected_sequence (hp : ∀ e, ψ (κ₀ e) = φ e)
    (hy : ∀ r, emit K (fun n => y n r) = ψ (V.ι r)) (r : B.R) :
    emit K (fun n => (y n).comp τ.map r) = φ (B.ι r) := by
  change emit K (fun n => y n (τ.map r)) = _
  rw [hy,τ.comm,hp]

theorem base_coordinates {J : Type} [Fintype J] (g : J → V.R)
    (hg : ∀ j, ∃ e, κ₀ e = V.ι (g j)) :
    ∃ p q : J → B.R, (∀ j, B.ι (q j) ≠ 0) ∧
      (∀ j, κ₀ (B.ι (p j) / B.ι (q j)) = V.ι (g j)) ∧
      ∀ (y : ℕ → V.R →ₐ[K] K) (ψ : Ω →+* Sequences K),
        (∀ r, emit K (fun n => y n r) = ψ (V.ι r)) →
        ∀ᶠ n in atTop, ∀ j, (y n).comp τ.map (q j) ≠ 0 ∧
          y n (g j) = (y n).comp τ.map (p j) / (y n).comp τ.map (q j) := by
  choose e he using hg
  choose p q hq he' using fun j => B.field (e j)
  have H (j) : κ₀ (B.ι (p j) / B.ι (q j)) = V.ι (g j) := by rw [he',he]
  refine ⟨p,q,hq,H,fun y ψ hy => eventually_all.mpr fun j => ?_⟩
  have hn : V.ι (τ.map (q j)) ≠ 0 := by rw [τ.comm]; exact (map_ne_zero _).mpr (hq j)
  have heq : g j * τ.map (q j) = τ.map (p j) := by
    apply V.inj
    rw [map_mul,← H,τ.comm,τ.comm,map_div₀]
    exact div_mul_cancel₀ _ ((map_ne_zero _).mpr (hq j))
  have hu : ∀ᶠ n in atTop, y n (τ.map (q j)) ≠ 0 :=
    unit_nonzero (by rw [hy]; exact (isUnit_iff_ne_zero.mpr hn).map ψ)
  filter_upwards [hu] with n hn'
  exact ⟨hn',(eq_div_iff hn').mpr ((map_mul (y n) _ _).symm.trans (congrArg (y n) heq))⟩

variable {L : V.X.Modules} {d : Metric V.π L}

set_option maxHeartbeats 1200000 in
theorem height (setup : Setup) (hl : IsLine L)
    (hd : IntegralGenerators V.i V.hi V.ι d κ₀) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (s : J → Γ(d.m.ext, ⊤))
      (hs : ∀ z, ∃ i, Generates d.m.ext (s i) z trivial) (p q : J → B.R),
      (∀ j, B.ι (q j) ≠ 0) ∧
      ∀ (m : ℕ → ℕ) (φ : E →+* Sequences K) (ψ : Ω →+* Sequences K)
        (y : ℕ → V.R →ₐ[K] K), SmallMap m φ → (∀ e, ψ (κ₀ e) = φ e) →
        (∀ r, emit K (fun n => y n r) = ψ (V.ι r)) →
        let w := fun n j => (y n).comp τ.map (p j) / (y n).comp τ.map (q j)
        let a := d.normalized s setup (d.generic_generation s hs) (d.regular_ratios s)
        Sublinear m (fun n => logHeight (w n)) ∧
        ∀ᶠ n in atTop, (∀ j, (y n).comp τ.map (q j) ≠ 0) ∧
          a.total (fun t => chartPoint V.i V.hi (y t)) n = logHeight (w n) := by
  obtain ⟨J,hJ,s,g,_,_,hs,_,hg,⟨j,_⟩,hv⟩ := hd
  have : Nonempty J := ⟨j⟩
  obtain ⟨p,q,hq,he,heq⟩ := τ.base_coordinates g hg
  refine ⟨J,hJ,this,s,hs,p,q,hq,?_⟩
  intro m φ ψ y hφ hp hy w a
  have hw (j : J) : φ (B.ι (p j) / B.ι (q j)) = emit K (fun n => w n j) := by
    rw [← hp,he,← hy]
    exact emit_eq.mpr ((heq y ψ hy).mono (fun _ h => (h j).2))
  refine ⟨tuple_small hφ w (fun j => ⟨_,hw j⟩),?_⟩
  filter_upwards [heq y ψ hy] with n hn
  obtain ⟨r,hr,hr'⟩ := hv (y n)
  have h : d.sections (chartPoint V.i V.hi (y n)) s = r • w n := by
    funext j
    exact (hr' j).trans (congrArg (r * ·) (hn j).2)
  refine ⟨fun j => (hn j).1,?_⟩
  exact (d.normalized_height (chartPoint V.i V.hi (y n)) setup hl s hs).trans
    ((congrArg logHeight h).trans (logHeight_smul_eq_logHeight _ hr))

end OverBase
end RPH.ModelHeight
