module

public import OAI.NumberTheory.Vojta.Statements
public import RPH.ModelGeneric
public import RPH.Limits

@[expose] public section


/-! Application interface for the fixed-field case of the truncated
inequality. The external theorem and the geometric comparisons are
explicit inputs. -/
noncomputable section
open Filter AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open scoped Classical
namespace RPH.VojtaUse
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] FieldOfDefinition.num

def Truncated : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    (X : Scheme.{0}) (π : X ⟶ sp K) [Smooth π] [IsProper π] [IsIntegral X]
    (D : X.IdealSheafData) (_ : HasNormalCrossings D)
    (A : X.Modules) (_ : IsLine A) (_ : Big π A)
    (M : CountingModel π) (r : ℕ) (_ : 1 ≤ r) (ε : ℝ) (_ : 0 < ε),
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ (D.support : Set X) ⊆ Z ∧
      ∀ (h_KD h_A : AlgPt π → ℝ), Weil (logCanonicalBundle π D) h_KD → Weil A h_A →
        ∃ C : ℝ, ∀ x : AlgPt π, ∀ P : FieldOfDefinition x,
          supp x.val ∉ Z → Module.finrank K P.F ≤ r →
          h_KD x ≤ normalizedLogDiscriminant P.F + count M D.support P.desc + ε * h_A x + C

variable {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra K R]
    {X : Scheme.{0}} {π : X ⟶ sp K}
local notation "K₀" => (⊥ : IntermediateField K (AlgebraicClosure K))

def point (i : sp R ⟶ X) (hi : i ≫ π = spMap (algebraMap K R))
    (p : R →ₐ[K] K) (F : Type) [Field F] [Algebra K F] : Pt π F :=
  ⟨Model.atPoint i p (algebraMap K F),Model.atPoint_over _ _ _ π hi⟩

def definitionField (i : sp R ⟶ X) (hi : i ≫ π = spMap (algebraMap K R))
    (p : R →ₐ[K] K) :
    FieldOfDefinition (point i hi p (AlgebraicClosure K)) where
  F := K₀
  num := NumberField.of_module_finite K _
  finite := inferInstance
  desc := point i hi p K₀
  extends_eq := by
    simp only [point,Model.atPoint,spMap,← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp]
    rfl
  minimal _ _ _ := bot_le

theorem degree (i : sp R ⟶ X) (hi : i ≫ π = spMap (algebraMap K R))
    (p : R →ₐ[K] K) : Module.finrank K (definitionField i hi p).F = 1 :=
  IntermediateField.finrank_bot

variable {F : Type} [Field F] [NumberField F] [Algebra K F]

theorem no_count (M : CountingModel π) (D : Set X) (x : Pt π F)
    (U : Set M.Y) (hU : IsOpen U) (hD : Disjoint U (M.j '' D))
    (h : ∀ w : Primes F, Good M w → ∀ y : sp (dvr w) ⟶ M.Y,
      spMap (dvr w).subtype ≫ y = x.val ≫ M.j → supp y ∈ U) :
    count M D x = 0 := by
  have hn (w : Primes F) : ¬Hit M D x w := by
    rintro ⟨hw,y,hy,hb⟩
    have he : closure (M.j '' D) ⊆ Uᶜ :=
      closure_minimal (Set.disjoint_left.mp hD.symm) hU.isClosed_compl
    exact he hb (h w hw y hy)
  simp [count,hn]

end RPH.VojtaUse
