module

public import RPH.LogEffective
public import RPH.PureParameter

@[expose] public section


/-! On the interior the local equation is a multiple of the usual
Jacobian. The exponent at a ramified divisor and the vanishing at a
contracted divisor are computed in that same equation. -/
noncomputable section
open Module KaehlerDifferential
open scoped nonZeroDivisors
namespace RPH.LogForm
variable {K C L ι α β : Type} [Field K] [CommRing C] [Field L]
    [Algebra K C] [Algebra K L] [Algebra C L] [IsScalarTower K C L] [IsFractionRing C L]

def partials (b : Basis ι C (KaehlerDifferential K C)) (j : ι) : Derivation K C C :=
  (b.coord j).compDer (D K C)

def jacobian (b : Basis ι C (KaehlerDifferential K C)) (x : ι → C) : Matrix ι ι C :=
  Matrix.of fun i j => partials b j (x i)

theorem partials_generic (b : Basis ι C (KaehlerDifferential K C)) (x : C) (j : ι) :
    dualDeriv (genericFrame L b) j (algebraMap C L x) = algebraMap C L (partials b j x) := by
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := L) C⁰
  change (genericFrame L b).repr (D K L (algebraMap C L x)) j = _
  rw [genericFrame,Basis.map_repr,LinearEquiv.trans_apply,
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    Basis.baseChange_repr_tmul,Algebra.smul_def,mul_one]
  rfl

variable {s l : ℕ} [Fintype α] [DecidableEq α] [Fintype β] (d : β → C)
    (b : Basis (Slots α s l) C (KaehlerDifferential K C)) (x : α → C)
    (t : Fin s → Cˣ) (z : Fin l → C)

def coordinates (x : α → C) (t : Fin s → Cˣ) (z : Fin l → C) : Slots α s l → C :=
  Sum.elim x (Sum.elim (fun j => t j) z)

def interior (r : L) (a : C) : L :=
  J d b x (fun i => algebraMap C L (t i)) (algebraMap C L ∘ z) r a

theorem interior_jacobian {r : L} {a : C} (ha : r * algebraMap C L a ∈ (algebraMap C L).range) :
    ∃ w : C, interior d b x t z r a =
      algebraMap C L ((jacobian b (coordinates x t z)).det * w) := by
  obtain ⟨c,hc⟩ := ha
  let f := algebraMap C L
  let δ := dualDeriv (genericFrame L b)
  let g : Slots α s l → C :=
    Sum.elim (fun _ => 1) (Sum.elim (fun i => ((t i)⁻¹ : Cˣ)) (fun _ => 1))
  let A := jacobian b (coordinates x t z)
  have hm : topMatrix δ (row δ ∘ (f ∘ x)) (fun i => f (t i)) (f ∘ z) =
      Matrix.of (fun i j => (f ∘ g) i * f.mapMatrix A i j) := by
    ext i j
    have hu (i : Fin s) : f ((t i)⁻¹ : Cˣ) = (f (t i))⁻¹ :=
      (inv_eq_of_mul_eq_one_right (by rw [← map_mul,Units.mul_inv,map_one])).symm
    rcases i with i|i|i <;>
      simp only [topMatrix,A,coordinates,row,logRow,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,
        Function.comp_apply,g,map_one,one_mul,Pi.smul_apply,smul_eq_mul,hu]
    · exact partials_generic _ _ _
    · exact congrArg (_ * ·) (partials_generic _ _ _)
    · exact partials_generic _ _ _
  refine ⟨(∏ i, g i) * (∏ i, d i) * c,?_⟩
  change r * (topMatrix δ (row δ ∘ (f ∘ x)) (fun i => f (t i)) (f ∘ z)).det *
    f (∏ i, d i) * f a = f (A.det * _)
  change f c = r * f a at hc
  rw [hm,Matrix.det_mul_column,← RingHom.map_det,map_mul,map_mul,map_mul,map_prod f g,hc]
  simp only [Function.comp_apply]
  ring

variable (y : Slots α s l → C) (P : Matrix (Slots α s l) (Slots α s l) C)
    (hP : IsUnit P.det) (hy : jacobian b y = P * jacobian b (coordinates x t z))
    {r : L} {a : C} (ha : r * algebraMap C L a ∈ (algebraMap C L).range)

include ha hP hy in
theorem adapted_jacobian {w : C} (hw : w ∣ (jacobian b y).det) :
    ∃ u : C, interior d b x t z r a = algebraMap C L (w*u) := by
  obtain ⟨v,hv⟩ := interior_jacobian d b x t z ha
  rw [hy,Matrix.det_mul,hP.dvd_mul_left] at hw
  obtain ⟨u,hu⟩ := hw
  exact ⟨u*v,by rw [hv,hu,mul_assoc]⟩

include ha hP hy in
theorem ramified_zero (i : Slots α s l) (u π : C) {e : ℕ} (he : 1 < e)
    (hi : y i = u * π ^ e) :
    ∃ v : C, interior d b x t z r a = algebraMap C L (π ^ (e - 1) * v) :=
  adapted_jacobian d b x t z y P hP hy ha
    (Series.jacobian_factor (partials b) y i u π (zero_lt_one.trans he) hi)

include ha hP hy in
theorem contracted_zero {i j : Slots α s l} (hij : i ≠ j) (π : C)
    (hi : π ∣ y i) (hj : π ∣ y j) :
    ∃ v : C, interior d b x t z r a = algebraMap C L (π * v) :=
  adapted_jacobian d b x t z y P hP hy ha
    (Series.contracted_factor (partials b) y hij π hi hj)

end RPH.LogForm
