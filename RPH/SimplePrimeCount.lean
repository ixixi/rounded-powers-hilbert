module

public import RPH.ModelHeightMetric
public import RPH.ProjectiveCount
public import RPH.SimplePrimeRadCount

@[expose] public section


/-! Specialize the truncated inequality with one additional reciprocal coordinate.
For an integer value of the original function, a hit forces divisibility in the
actual field of definition appearing in the counting term. -/
noncomputable section
open Filter AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField OAI.NumberTheory.Vojta
open RPH.VojtaUse RPH.Projection RPH.Parameters RPH.GenericGerms RPH.GenericLaurent RPH.Laurent
open RPH.ModelHeight RPH.ProjectiveLine
open scoped Classical
namespace RPH.SimplePrime
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] FieldOfDefinition.num chart_open

variable {K F R : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    [CommRing R] [Algebra K R] {X : Scheme.{0}} {π : X ⟶ sp K} (M : CountingModel π)
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} (f : LocalFrame a K) (P : Split (f.W c) p l)
    (z : ℕ → Fin k → ℤ) (m : ℕ → ℕ)
    (i : sp R ⟶ X) (hi : i ≫ π = spMap (algebraMap K R))
    (u : Option (Index f.s l) → R) (x : ℕ → R →ₐ[K] K)
    (a₀ : Option (Index f.s l) → (X ⟶ line))
    (b : ℕ → ℤ)
    (hs : Weighted.Admissible f (places M))
    (ha : ∀ j, i ≫ a₀ j = atValue (u j) ≫ ProjectiveLine.chart)
    (hx : ∀ᶠ n in atTop, ∀ j, x n (u (some j)) = value f P z m n j)
    (hb : ∀ᶠ n in atTop, x n (u none) = (b n : K)⁻¹)

omit [NumberField K] in
theorem integral_inverse (w : Primes F) (d : ℤ) (h : (d : 𝓞 F) ∉ w.asIdeal) :
    w.valuation F (algebraMap K F (d : K)⁻¹) ≤ 1 := by
  have he := (w.valuation_eq_one_iff_notMem (K := F)).mpr h
  rw [map_intCast] at he
  rw [map_inv₀,map_intCast,map_inv₀,he,inv_one]

include hs ha hx hb in
theorem hit_implies_mem (q : Option (Index f.s l) → (M.Y ⟶ line))
    (hq : ∀ j, M.j ≫ q j = a₀ j) (F : Type) [Field F] [NumberField F] [Algebra K F] :
    ∀ᶠ n in atTop, ∀ w : Primes F,
      Hit M (commonOpen a₀ (fun _ => ProjectiveLine.chart))ᶜ (point i hi (x n) F) w →
        (b n : 𝓞 F) ∈ w.asIdeal := by
  filter_upwards [hx,hb] with n hn hbn
  rintro w ⟨hw,y,hy,hc⟩
  by_contra h
  have hh : Function.Injective (dvr w).subtype := fun _ _ h => Subtype.ext h
  have hval (j) : w.valuation F (algebraMap K F (x n (u j))) ≤ 1 := by
    cases j with
    | none => rw [hbn]; exact integral_inverse (K := K) w _ h
    | some j =>
      rw [hn]
      exact integral_coordinates f P z m _ hs w (good_under M hw) n j
  let r (j) : dvr w := ⟨algebraMap K F (x n (u j)),hval j⟩
  have he : closure (M.j '' (commonOpen a₀ (fun _ => ProjectiveLine.chart))ᶜ) ⊆
      (commonOpen q (fun _ => ProjectiveLine.chart))ᶜ := by
    apply closure_minimal _ (open_common _ _).isClosed_compl
    rintro _ ⟨v,hv,rfl⟩ hv'
    apply hv
    intro j
    rw [← hq]
    exact hv' j
  refine he hc (reduction hh q (fun _ => ProjectiveLine.chart) y r ?_ (IsLocalRing.closedPoint _))
  intro j
  rw [← Category.assoc,hy,Category.assoc,hq]
  change (pull ((algebraMap K F).comp (x n).toRingHom) ≫ i) ≫ _ = _
  rw [Category.assoc,ha,← Category.assoc,atValue_map]
  rfl

variable [IsDomain R] [IsOpenImmersion i] [Smooth π] [IsProper π] [AlgebraicGeometry.IsIntegral X]

set_option maxHeartbeats 800000 in
theorem count_inequality (setup : Setup) (theoremA : Truncated)
    (D : X.IdealSheafData) (hD : HasSimpleNormalCrossings D)
    (A : X.Modules) (hL : IsLine A) (hB : Big π A)
    (d : Metric π (logCanonicalBundle π D)) (e : Metric π A)
    (hn : ∀ r, r ≠ 0 → ∀ᶠ n in atTop, x n r ≠ 0) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ n in atTop,
      d.height (point i hi (x n) K) ≤ count M D.support (definitionField i hi (x n)).desc +
        ε * e.height (point i hi (x n) K) + C := by
  intro ε he
  have log := (setup.variety π).log inferInstance
  have hsn := log.snc D hD
  obtain ⟨g,hg,hg'⟩ := exact_height (R := R) setup (log.canonical D hsn).1 d
  obtain ⟨h,hh,hh'⟩ := exact_height (R := R) setup hL e
  obtain ⟨Z,hc,hne,_,hv⟩ := theoremA X π D hsn A hL hB M 1 le_rfl ε he
  obtain ⟨C,hC⟩ := hv g h hg hh
  let K₀ := (⊥ : IntermediateField K (AlgebraicClosure K))
  let _ : NumberField K₀ := NumberField.of_module_finite K _
  refine ⟨normalizedLogDiscriminant K₀ + C,?_⟩
  have hz := RPH.Model.avoids i x hn (algebraMap K (AlgebraicClosure K))
    (IsLocalRing.closedPoint _) Z hc hne
  filter_upwards [hz] with n hZ
  have hineq := hC _ (definitionField i hi (x n)) hZ (degree i hi (x n)).le
  rw [hg',hh',add_assoc _ (count ..),add_comm (normalizedLogDiscriminant _),add_assoc] at hineq
  exact hineq

attribute [local instance] RPH.ProjectiveLine.proper

set_option maxHeartbeats 800000 in
include ha hx hb in
theorem radical_bound (setup : Setup) (theoremA : Truncated)
    (S : Finset (FinitePlace K)) (hS : Weighted.Admissible f S)
    (D : X.IdealSheafData) (hD : HasSimpleNormalCrossings D)
    (hd : (D.support : Set X) = (commonOpen a₀ (fun _ => ProjectiveLine.chart))ᶜ)
    (A : X.Modules) (hL : IsLine A) (hB : Big π A)
    (d : Metric π (logCanonicalBundle π D)) (e : Metric π A)
    (hn : ∀ r, r ≠ 0 → ∀ᶠ n in atTop, x n r ≠ 0)
    (hne : ∀ᶠ n in atTop, b n ≠ 0) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ n in atTop,
      d.height (point i hi (x n) K) ≤ lograd (b n) + ε * e.height (point i hi (x n) K) + C := by
  intro ε he
  obtain ⟨M,q,hM,hq⟩ := spread (π := π) setup S a₀
  obtain ⟨C,hC⟩ := count_inequality M i hi x setup theoremA D hD A hL hB d e hn ε he
  have hs' : Weighted.Admissible f (places M) := hM.symm ▸ hS
  let K₀ := (⊥ : IntermediateField K (AlgebraicClosure K))
  let _ : NumberField K₀ := NumberField.of_module_finite K _
  have hh := hit_implies_mem M f P z m i hi u x a₀ b hs' ha hx hb q hq K₀
  refine ⟨C,?_⟩
  filter_upwards [hC,hne,hh] with n h hne' hw
  rw [hd] at h
  exact h.trans (add_le_add_left (add_le_add_left
    (count_le_lograd M _ _ _ hne' hw) _) _)

end RPH.SimplePrime
