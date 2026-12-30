module

public import RPH.LogHeads
public import RPH.LogPivot

@[expose] public section


/-! The determinant coefficient of the fixed rational top form in a
basis of differentials. Integral changes of basis give unit multiples. -/
noncomputable section
open Module KaehlerDifferential
open scoped nonZeroDivisors
namespace RPH.LogForm
variable {C K L ι α : Type} [CommRing C] [Field K] [Field L] [Algebra K L]

def DifferentialFrame (O : Subring L) (b : Basis ι L (KaehlerDifferential K L)) : Prop :=
  IntegralFrame O (dualDeriv b) ∧ ∀ i, ∃ x ∈ O, b i = D K L x

theorem exact_generic_frame [Algebra K C] [Algebra C L] [IsScalarTower K C L]
    [IsFractionRing C L] (b : Basis ι C (KaehlerDifferential K C))
    (v : ι → C) (hv : ∀ i, b i = D K C (v i)) :
    DifferentialFrame (algebraMap C L).range (genericFrame L b) := by
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := L) C⁰
  refine ⟨integral_frame b,fun i => ⟨_,⟨v i,rfl⟩,?_⟩⟩
  rw [genericFrame,Basis.map_apply,← LinearEquiv.eq_symm_apply,
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,Basis.baseChange_apply,hv]

theorem frame_entries {O : Subring L} {b c : Basis ι L (KaehlerDifferential K L)}
    (hb : DifferentialFrame O b) (hc : DifferentialFrame O c) (i j : ι) :
    b.repr (c i) j ∈ O := by
  obtain ⟨t,ht,he⟩ := hc.2 i
  rw [he]
  exact hb.1 _ ht j

variable {s l : ℕ} [Fintype α] [DecidableEq α]

def volume (b : Basis (Slots α s l) L (KaehlerDifferential K L))
    (u : α → L) (t : Fin s → L) (Z : Fin l → L) : L :=
  (topMatrix (dualDeriv b) (row (dualDeriv b) ∘ u) t Z).det

def formRows (K : Type) [Field K] [Algebra K L]
    (u : α → L) (t : Fin s → L) (Z : Fin l → L) :
    Slots α s l → KaehlerDifferential K L :=
  Sum.elim (D K L ∘ u) (Sum.elim (fun i => (t i)⁻¹ • D K L (t i)) (D K L ∘ Z))

theorem volume_matrix (b : Basis (Slots α s l) L (KaehlerDifferential K L))
    (u : α → L) (t : Fin s → L) (Z : Fin l → L) :
    volume b u t Z = (b.toMatrix (formRows K u t Z)).det := by
  rw [volume,← Matrix.det_transpose]
  apply congrArg Matrix.det
  ext i j
  rcases j with j|j|j
  · rfl
  · rw [Basis.toMatrix_apply]
    simp [formRows,topMatrix,logRow,row,dualDeriv]
  · rfl

theorem volume_unit {g : C →+* L} (hi : Function.Injective g)
    {b c : Basis (Slots α s l) L (KaehlerDifferential K L)}
    (hb : DifferentialFrame g.range b) (hc : DifferentialFrame g.range c)
    (u : α → L) (t : Fin s → L) (Z : Fin l → L) :
    Related g (volume b u t Z) (volume c u t Z) := by
  rw [volume_matrix,volume_matrix]
  exact determinant_unit hi _ _ (frame_entries hb hc) (frame_entries hc hb) _

end RPH.LogForm
