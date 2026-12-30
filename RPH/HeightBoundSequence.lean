module

public import RPH.HeightBoundBundle
public import RPH.HeightBoundGrowth
public import RPH.BasePoints

@[expose] public section


/-! The three heights along the actual sequence of lifts. Arbitrary
fixed projective coordinates on the parameter model are allowed. -/
noncomputable section
open Filter CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta Height
open RPH.Projection RPH.GenericGerms RPH.GenericIndependence RPH.Parameters
open RPH.GenericBounds RPH.GenericLaurent RPH.Laurent RPH.Series
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
attribute [local instance] Base.ring Base.alg Base.ft Base.dom Base.integral Base.op

variable {K E Ω I J : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω}
    {x : I → E} {V : Cover f P ρ η} {B : Base ρ x}
    {m : ℕ → ℕ} {φ : E →+* Sequences K} {ψ : Ω →+* Sequences K}
    {b : ℕ → B.R →ₐ[K] K} {y : ℕ → V.R →ₐ[K] K}
    {H : V.X.Modules} {d : Metric V.π H}

open HeightBound
namespace HeightBound

/-- The projective height before division by the field degree. -/
def base [Finite J] (B : Base ρ x) (b : ℕ → B.R →ₐ[K] K) (e : B.X ⟶ projectiveSpace J)
    (n : ℕ) : ℝ := ProjectiveCoordinates.height ((chartPoint B.i B.hi (b n)).val ≫ e)

def three [Finite J] (B : Base ρ x) (b : ℕ → B.R →ₐ[K] K) (e : B.X ⟶ projectiveSpace J)
    (f : LocalFrame a K) (P : Split (f.W c) p l) (z : ℕ → Fin k → ℤ) (m : ℕ → ℕ) (n : ℕ) : ℝ :=
  cost (base B b e n) (torus f (m n)) (atZ f P z (m n))

theorem three_le [Finite J] (hb : B.Realizes φ b) (hs : SmallMap m φ)
    (e : B.X ⟶ projectiveSpace J) (hm : StrictMono m) (z : ℕ → Fin k → ℤ)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c)))) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop, three B b e f P z m n ≤ R * m n := by
  obtain ⟨R,hR,h⟩ := cost_growth f P hm (B.projective_height hb hs e) z he
  refine ⟨R,hR,?_⟩
  filter_upwards [h,hm.tendsto_atTop.eventually (eventually_gt_atTop 0)] with n hn hp
  exact (div_le_iff₀ (by exact_mod_cast hp : (0:ℝ) < m n)).mp hn

theorem total_le {A C : ℝ} {h t : ℕ → ℝ} (hA : 0 < A) (hC : 0 < C)
    (hf : ∀ᶠ n in atTop, h n ≤ C * t n)
    (ht : ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop, t n ≤ R * m n) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, A * h n ≤ D * m n := by
  obtain ⟨R,hR,h⟩ := ht
  refine ⟨A*(C*R),by positivity,?_⟩
  filter_upwards [hf,h] with n hn hb
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hn.trans (mul_le_mul_of_nonneg_left hb hC.le)) hA.le

end HeightBound

namespace OverBase

variable [Fintype I] (τ : OverBase V B)
local notation "R₀" => RingOf E f.s l
local notation "κ₀" => RingHom.comp (algebraMap R₀ Ω) (algebraMap E R₀)

/-- The sum formula on the chart gives the three coordinate groups
on the chosen lift, including its fixed parameter realization. -/
theorem height_identity
    (hd : ∀ q : V.R →ₐ[K] K, Module.finrank ℚ K * d.height (chartPoint V.i V.hi q) =
      ∑ j, logHeight₁ (q (τ.functions j)))
    (hb : B.Realizes φ b) (z : ℕ → Fin k → ℤ)
    (hψ : ∀ v : R₀, ψ (algebraMap R₀ Ω v) = observe f φ P z m v)
    (hy : ∀ r, emit K (fun n => y n r) = ψ (V.ι r)) :
    ∀ᶠ n in atTop, Module.finrank ℚ K * d.height (chartPoint V.i V.hi (y n)) =
      pairs (fun i => b n (B.u i)) + (pairs (torus f (m n)) + pairs (atZ f P z (m n))) := by
  have hp (e : E) : ψ (κ₀ e) = φ e := by rw [RingHom.comp_apply,hψ,observe,eval_constant]
  have hv : B.Realizes φ (fun n => (y n).comp τ.map) := τ.projected_sequence hp hy
  have hc : ∀ᶠ n in atTop, ∀ i, y n (V.u i) = ModelHeight.value f P z m n i := by
    refine eventually_all.mpr fun i => emit_eq.mp ?_
    rw [hy,V.hu,coordinates f P z m φ ψ hψ]
  filter_upwards [B.unique_eventually hv hb,hc] with n hn h
  have hx (i) : y n (τ.map (B.u i)) = b n (B.u i) := DFunLike.congr_fun hn (B.u i)
  rw [hd,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [functions,Sum.elim_inl,Sum.elim_inr,hx,h,ModelHeight.value,torus,pairs]

theorem height_comparison [Finite J]
    (hd : ∀ q : V.R →ₐ[K] K, Module.finrank ℚ K * d.height (chartPoint V.i V.hi q) =
      ∑ j, logHeight₁ (q (τ.functions j)))
    (hb : B.Realizes φ b) (hs : SmallMap m φ)
    (e : B.X ⟶ projectiveSpace J) (hpos : 0 < f.s) (hm : StrictMono m) (z : ℕ → Fin k → ℤ)
    (hψ : ∀ v : R₀, ψ (algebraMap R₀ Ω v) = observe f φ P z m v)
    (hy : ∀ r, emit K (fun n => y n r) = ψ (V.ι r)) :
    ∀ᶠ n in atTop, 0 ≤ d.height (chartPoint V.i V.hi (y n)) ∧
      d.height (chartPoint V.i V.hi (y n)) ≤ (1 + f.s + l : ℝ) * three B b e f P z m n := by
  have hx : Sublinear m (fun n => pairs (fun i => b n (B.u i))) :=
    sum_small (f := fun i n => logHeight₁ (b n (B.u i))) fun i => hs _ _ (hb (B.u i)).symm
  filter_upwards [τ.height_identity hd hb z hψ hy,absorbs f hpos hm hx] with n hn ht
  have he := HeightBound.compare (base B b e n) _ _ _ (atZ f P z (m n))
    (logHeight_nonneg _) (pairs_nonneg _) ht hn
  simpa only [Fintype.card_fin,three,cost] using he

/-- The total-height conclusion has exactly the form used by the
outside-place estimate. It follows here from the three-height comparison. -/
theorem height_upper [Finite J]
    (hd : ∀ q : V.R →ₐ[K] K, Module.finrank ℚ K * d.height (chartPoint V.i V.hi q) =
      ∑ j, logHeight₁ (q (τ.functions j)))
    (hb : B.Realizes φ b) (hs : SmallMap m φ)
    (e : B.X ⟶ projectiveSpace J) (hpos : 0 < f.s) (hm : StrictMono m) (z : ℕ → Fin k → ℤ)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))))
    (hψ : ∀ v : R₀, ψ (algebraMap R₀ Ω v) = observe f φ P z m v)
    (hy : ∀ r, emit K (fun n => y n r) = ψ (V.ι r)) :
    (∀ᶠ n in atTop, 0 ≤ d.height (chartPoint V.i V.hi (y n)) ∧
      d.height (chartPoint V.i V.hi (y n)) ≤ (1 + f.s + l : ℝ) * three B b e f P z m n) ∧
    (∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop, three B b e f P z m n ≤ R * m n) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      d.total (fun j => chartPoint V.i V.hi (y j)) n ≤ C * m n) := by
  have hu := τ.height_comparison hd hb hs e hpos hm z hψ hy
  have ht := three_le (P := P) hb hs e hm z he
  exact ⟨hu,ht,HeightBound.total_le (A := (Module.finrank ℚ K : ℝ))
    (by exact_mod_cast Module.finrank_pos) (by positivity) (hu.mono fun _ h => h.2) ht⟩

end OverBase
end RPH.ModelHeight
