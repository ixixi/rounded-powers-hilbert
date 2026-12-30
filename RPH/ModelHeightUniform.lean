module

public import RPH.ModelHeightLocalBound

@[expose] public section


/-! Uniformity over all rational points and all principal subcharts.
A sequence violating the bound would contradict the local estimate
for the fixed ultrafilter. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.ModelHeight.Fibre RPH.Projection RPH.Laurent RPH.LogForm
open RPH.DivisorOrder RPH.Series
open scoped Classical
namespace RPH.ModelHeight.Cover
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper Family.ft
variable {K E Ω α : Type} [Field K] [NumberField K] [Field E] [Field Ω] [Fintype α]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    [Algebra K E] [Algebra E Ω] [Algebra K Ω]
    {M : Arithmetic V.π} {F : Family (V.i ≫ M.j) V.ι}
    (L : ∀ y, LocalData V y) (σ : V.X.functionField ≃+* Ω)

attribute [local instance] PoleChart.inhabited

variable {n : ℕ} {e : E} (D : V.Correction M F n e) (m : ℕ)

variable {L σ D m} (A : CorrectedChart L σ D m)
local notation "valOf" => OAI.NumberTheory.Vojta.value

variable {H B : V.X.Modules} (d : Metric V.π H) (b : Metric V.π B)
    (R : RationalFrame (V := V) (H := H)) (S : RationalFrame (V := V) (H := B))

open Filter RPH.ModelHeight.Bounded RPH.Moving RPH.Box

theorem point_bound (setup : Setup) (hH : IsLine H) (hB : IsLine B)
    (hσ : Compatible V σ) (hc : ∀ y, (L y).embed = fromStalk σ y)
    (h : RealizesJ d b R S L) (T : Finset (FinitePlace K)) (v : Moving.Place T) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : V.R →ₐ[K] K,
      let x := chartPoint V.i V.hi g
      ∀ (hr : supp x.val ∈ R.U) (hs : supp x.val ∈ S.U),
        d.normAt x (R.value d x hr) T v * b.normAt x (S.value b x hs) T v ≤
          C * ∏ i : Fin l, max 1 (absolute v
            (g (translated f P V.u V.tor (chartIndex f T v) i))) := by
  dsimp only
  by_contra! hno
  choose g hr hs hn using fun n : ℕ => hno ((n:ℝ)+1) (by positivity)
  obtain ⟨C,hC,hb⟩ := local_bound d b R S setup hH hB hσ hc h T v g
  obtain ⟨n,hb',hn'⟩ := (hb.and
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop C) |>.filter_mono Nat.hyperfilter_le_atTop)).exists
  apply (hn n).not_ge
  refine (hb' (hr n) (hs n)).trans ?_
  exact mul_le_mul_of_nonneg_right (hn'.trans (le_add_of_nonneg_right zero_le_one))
    (Finset.prod_nonneg fun _ _ => zero_le_one.trans (le_max_left _ _))

set_option maxHeartbeats 800000 in
theorem uniform_bound (setup : Setup) (hH : IsLine H) (hB : IsLine B)
    (hσ : Compatible V σ) (hc : ∀ y, (L y).embed = fromStalk σ y)
    (h : RealizesJ d b R S L) (U : Finset (FinitePlace K)) :
    ∃ C : Moving.Place U → ℝ, (∀ v, 0 < C v) ∧
      ∀ (r : V.R) (hr : r ≠ 0),
        let Z := V.localize r hr
        ∀ y : Z.R →ₐ[K] K,
          let x : Pt V.π K := chartPoint Z.i Z.hi y
          ∀ (hu : supp x.val ∈ R.U) (hw : supp x.val ∈ S.U) (v : Moving.Place U),
            d.normAt x (R.value d x hu) U v * b.normAt x (S.value b x hw) U v ≤
              C v * ∏ i : Fin l, max 1 (absolute v
                (y (translated f P Z.u Z.tor (chartIndex f U v) i))) := by
  choose C hC hb using point_bound d b R S setup hH hB hσ hc h U
  refine ⟨C,hC,?_⟩
  intro r hr Z y x hu hw v
  let g : V.R →ₐ[K] Z.R := IsScalarTower.toAlgHom K V.R (Localization.Away r)
  have hx : x = chartPoint V.i V.hi (y.comp g) := by
    apply Subtype.ext
    change spMap y.toRingHom ≫ restrictChart r ≫ V.i = spMap (y.comp g).toRingHom ≫ V.i
    erw [← Category.assoc,restrictChart,sp_comp]
    rfl
  have ht (i) : translated f P Z.u Z.tor (chartIndex f U v) i =
      g (translated f P V.u V.tor (chartIndex f U v) i) :=
    translate_map f P g V.u V.tor _ i
  simp_rw [ht]
  revert hu hw
  rw [hx]
  exact hb v (y.comp g)

end RPH.ModelHeight.Cover
