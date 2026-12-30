module

public import RPH.LogGeneric
public import RPH.LogSupport
public import RPH.LogTranslation

@[expose] public section


/-! Stalk equations in the actual relative cotangent bundle, for any
smooth model on which the boundary has local prime equations. -/
noncomputable section
namespace RPH.LogForm
open Module KaehlerDifferential
open scoped nonZeroDivisors

variable {K C L ι α β : Type} [Field K] [CommRing C] [IsDomain C] [Field L]
    [Algebra K C] [Algebra K L] [Algebra C L] [IsScalarTower K C L] [IsFractionRing C L]

def genericFrame (L : Type) [Field L] [Algebra K L] [Algebra C L] [IsScalarTower K C L]
    [IsFractionRing C L] (b : Basis ι C (KaehlerDifferential K C)) :
    Basis ι L (KaehlerDifferential K L) :=
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := L) C⁰
  (b.baseChange L).map (tensorKaehlerEquivOfFormallyEtale K C L)

omit [IsDomain C] in
theorem integral_frame (b : Basis ι C (KaehlerDifferential K C)) :
    IntegralFrame (algebraMap C L).range (dualDeriv (genericFrame L b)) := by
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := L) C⁰
  rintro _ ⟨x,rfl⟩ j
  refine ⟨b.repr (D K C x) j,?_⟩
  change _ = (genericFrame L b).repr (D K L (algebraMap C L x)) j
  rw [genericFrame,Basis.map_repr,LinearEquiv.trans_apply,
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    Basis.baseChange_repr_tmul,Algebra.smul_def,mul_one]

variable [Fintype β] (d : β → C)

/-- The inverse image of the zero locus lies in the boundary, as sets. -/
def Supported (x : C) : Prop :=
  ∀ p : Ideal C, p.IsPrime → x ∈ p → (∏ b, d b) ∈ p

/-- At least one of the two charts of the target projective line
contains the image of the given point. -/
def TorusChart (t : L) : Prop :=
  ∃ x : C, Supported d x ∧ (t = algebraMap C L x ∨ t = (algebraMap C L x)⁻¹)

def AffineChart (U : L) (h : C) : Prop :=
  (h = 1 ∧ U ∈ (algebraMap C L).range) ∨ (U = (algebraMap C L h)⁻¹ ∧ Supported d h)

variable (hd : ∀ b, Prime (d b))

include hd in
theorem torus_monomial {t : L} (ht : TorusChart d t) :
    Monomial (algebraMap C L).range (algebraMap C L ∘ d) t := by
  obtain ⟨x,hx,h⟩ := ht
  have hm := supported_monomial _ (IsFractionRing.injective C L) d hd hx
  rcases h with rfl|rfl
  · exact hm
  exact hm.inv

include hd in
theorem infinity_equation {U : L} {h : C} (hu : AffineChart d U h) :
    InfinityEquation (algebraMap C L).range (algebraMap C L ∘ d) U (algebraMap C L h) := by
  rcases hu with ⟨rfl,hu⟩ | ⟨hu,hh⟩
  · exact .inl ⟨map_one _,hu⟩
  exact .inr ⟨hu,⟨_,rfl⟩,supported_monomial _ (IsFractionRing.injective C L) d hd hh⟩

variable {s l : ℕ} [Fintype α] [DecidableEq α]
    (b : Basis (Slots α s l) C (KaehlerDifferential K C)) (u : α → C)
    (t : Fin s → L) (Z : Fin l → L)

/-- A single equation, independent of the affine chart. -/
def J (c : L) (a : C) : L :=
  let δ := dualDeriv (genericFrame L b)
  equation δ (row δ ∘ (algebraMap C L ∘ u)) t Z c (algebraMap C L a)
    (algebraMap C L (∏ i, d i))

include hd in
theorem effective_at (ht : ∀ i, TorusChart d (t i))
    (χ : (Fin s → ℤ) → L) (h₀ : χ 0 = 1) (hm : ∀ i j, χ (i+j) = χ i * χ j)
    (ht' : ∀ i, χ (Pi.single i 1) = t i) (S : Finset (Fin s → ℤ))
    (q : (Fin s → ℤ) → Fin l → K) (h : Fin l → C)
    (hu : ∀ i, AffineChart d (shifted Z χ S q i) (h i))
    {c : L} {a : C} (ha : c * algebraMap C L a ∈ (algebraMap C L).range) :
    J d b u t Z c a * algebraMap C L (∏ i, h i) ∈ (algebraMap C L).range := by
  let δ := dualDeriv (genericFrame L b)
  let B := row δ ∘ (algebraMap C L ∘ u)
  have hr := integral_frame (L := L) b
  have hb (i) : Regular (algebraMap C L).range (B i) := hr _ ⟨u i,rfl⟩
  have hn (i) : algebraMap C L (d i) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective C L)).mpr (hd i).ne_zero
  have hh := effective δ B t (shifted Z χ S q) _ (algebraMap C L ∘ d) hr hb
    (fun i => ⟨d i,rfl⟩) hn (fun i => torus_monomial d hd (ht i))
    (algebraMap C L ∘ h) (fun i => infinity_equation d hd (hu i)) ha
  change c * (topMatrix δ B t Z).det * algebraMap C L (∏ i, d i) * algebraMap C L a *
    algebraMap C L (∏ i, h i) ∈ _
  rw [translate_form δ B t Z χ h₀ hm ht' S q,map_prod,map_prod]
  exact hh

end RPH.LogForm
