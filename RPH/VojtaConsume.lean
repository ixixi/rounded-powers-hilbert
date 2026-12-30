module

public import RPH.VojtaUse
public import RPH.IntegralObservation

@[expose] public section


/-! Specialization to the base number field, and subsequent use of the
two height comparisons on the fixed model. -/
noncomputable section
open Filter AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.GenericGerms RPH.Parameters RPH.Box
open scoped Classical
namespace RPH.VojtaUse
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] FieldOfDefinition.num
variable {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra K R]
    [IsDomain R] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ sp K} [Smooth π] [IsProper π] (i : sp R ⟶ X) [IsOpenImmersion i]
    (hi : i ≫ π = spMap (algebraMap K R))
    (D : X.IdealSheafData) (A : X.Modules) (M : CountingModel π)
    (p : ℕ → R →ₐ[K] K) (hK hA : AlgPt π → ℝ)
local notation "K₀" => (⊥ : IntermediateField K (AlgebraicClosure K))

def interior (U : Set M.Y) : Prop :=
  let _ : NumberField K₀ := NumberField.of_module_finite K _
  ∀ᶠ n in atTop, ∀ w : Primes K₀, Good M w → ∀ y : sp (dvr w) ⟶ M.Y,
    spMap (dvr w).subtype ≫ y = (point i hi (p n) K₀).val ≫ M.j → supp y ∈ U

set_option maxHeartbeats 800000 in
theorem inequality (theoremA : Truncated) (hD : HasNormalCrossings D)
    (hl : IsLine A) (hb : Big π A)
    (hk : Weil (logCanonicalBundle π D) hK) (ha : Weil A hA)
    (hn : ∀ a : R, a ≠ 0 → ∀ᶠ n in atTop, p n a ≠ 0)
    (U : Set M.Y) (ho : IsOpen U) (hu : Disjoint U (M.j '' (D.support : Set X)))
    (hint : interior i hi M p U) :
    ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ᶠ n in atTop,
      hK (point i hi (p n) (AlgebraicClosure K)) ≤
        ε * hA (point i hi (p n) (AlgebraicClosure K)) + B := by
  intro ε he
  obtain ⟨Z,hc,hne,_,h⟩ := theoremA X π D hD A hl hb M 1 le_rfl ε he
  obtain ⟨C,hC⟩ := h hK hA hk ha
  let _ : NumberField K₀ := NumberField.of_module_finite K _
  refine ⟨normalizedLogDiscriminant K₀ + C,?_⟩
  have hz := Model.avoids i p hn (algebraMap K (AlgebraicClosure K))
    (IsLocalRing.closedPoint _) Z hc hne
  filter_upwards [hz,hint] with n hZ hU
  have hineq := hC _ (definitionField i hi (p n)) hZ (degree i hi (p n)).le
  have hc' := no_count M D.support (point i hi (p n) K₀) U ho hu hU
  change hK _ ≤ normalizedLogDiscriminant K₀ + count M D.support (point i hi (p n) K₀) + _ + C at hineq
  rw [hc',add_zero,add_comm (normalizedLogDiscriminant K₀),add_assoc] at hineq
  exact hineq

theorem denominator {m : ℕ → ℕ} (hm : StrictMono m)
    (theoremA : Truncated) (hD : HasNormalCrossings D)
    (hl : IsLine A) (hb : Big π A)
    (hk : Weil (logCanonicalBundle π D) hK) (ha : Weil A hA)
    (hn : ∀ a : R, a ≠ 0 → ∀ᶠ n in atTop, p n a ≠ 0)
    (U : Set M.Y) (ho : IsOpen U) (hu : Disjoint U (M.j '' (D.support : Set X)))
    (hint : interior i hi M p U)
    (outside inside base aux : ℕ → ℝ)
    (hnn : ∀ᶠ n in atTop, 0 ≤ outside n)
    (hsum : ∀ᶠ n in atTop, outside n + inside n ≤
      hK (point i hi (p n) (AlgebraicClosure K)) + base n)
    (hbase : Sublinear m base) (haux : Sublinear m aux)
    (hinside : ∃ loss, Sublinear m loss ∧ ∀ᶠ n in atTop, -loss n ≤ inside n)
    (hample : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      hA (point i hi (p n) (AlgebraicClosure K)) ≤ C * m n)
    (S : Finset (NumberField.FinitePlace K)) (ξ : R)
    (c : ℝ) (hle : ∀ᶠ n in atTop, fee S (p n ξ) ≤ c * outside n + aux n) :
    Low S m (emit K (fun n => p n ξ)) := by
  have hv := inequality i hi D A M p hK hA theoremA hD hl hb hk ha hn U ho hu hint
  have he := outside_sublinear hm outside inside _ base _ hnn hsum hbase hinside hample hv
  exact low_of _ (pole_sublinear c he haux (Eventually.of_forall
    (fun n => (IntegralCost.fee_le S (p n ξ)).1)) hle)

end RPH.VojtaUse
