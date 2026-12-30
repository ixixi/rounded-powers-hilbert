module

public import RPH.LogVolume

@[expose] public section


/-! Coefficients of the parameter volume form and the ordinary
Jacobian of the product chart. All rows use the fixed ground field. -/
noncomputable section
open Module KaehlerDifferential
namespace RPH.LogForm
variable {K E L C ι : Type} [Field K] [Field E] [Field L] [CommRing C]
    [Algebra K E] [Fintype ι] [DecidableEq ι]

/-- Coefficient of the top differential of u with the squared infinity
equations included. The empty parameter family has coefficient one. -/
def correctedBase (b : Basis ι E (KaehlerDifferential K E)) (u p : ι → E) : E :=
  (Matrix.of (row (dualDeriv b) ∘ u)).det * ∏ i, p i ^ 2

theorem correctedBase_ne_zero [CharZero K] (b : Basis ι E (KaehlerDifferential K E))
    {u p : ι → E} (hu : IsTranscendenceBasis K u) {A : Subring E}
    (hp : ∀ i, Infinity A (u i) (p i)) : correctedBase b u p ≠ 0 := by
  refine mul_ne_zero (differential_det b hu) (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ ?_)
  rcases hp i with ⟨he,_⟩|⟨he,_⟩
  · rw [he]; exact one_ne_zero
  exact left_ne_zero_of_mul_eq_one he

theorem correctedBase_regular {A : Subring E}
    {b : Basis ι E (KaehlerDifferential K E)} (hb : DifferentialFrame A b)
    {u p : ι → E} (hp : ∀ i, Infinity A (u i) (p i)) : correctedBase b u p ∈ A := by
  rw [correctedBase,mul_comm,← Matrix.det_mul_column]
  apply regular_det
  intro i j
  change p i ^ 2 * dualDeriv b j (u i) ∈ A
  rcases hp i with ⟨he,hm⟩|⟨he,hm⟩
  · rw [he,one_pow,one_mul]
    exact hb.1 _ hm j
  have hn := left_ne_zero_of_mul_eq_one he
  have H := reciprocal_derivative (dualDeriv b j) (p i) hn
  rw [inv_eq_of_mul_eq_one_right he,neg_mul] at H
  rw [← neg_neg (_ * _),H]
  exact A.neg_mem (hb.1 _ hm j)

theorem correctedBase_related {g : C →+* E} (hi : Function.Injective g)
    {b c : Basis ι E (KaehlerDifferential K E)}
    (hb : DifferentialFrame g.range b) (hc : DifferentialFrame g.range c)
    {u p q : ι → E} (hp : ∀ i, Infinity g.range (u i) (p i))
    (hq : ∀ i, Infinity g.range (u i) (q i)) :
    Related g (correctedBase b u p) (correctedBase c u q) := by
  apply related_mul
  · have he (d : Basis ι E (KaehlerDifferential K E)) :
        Matrix.of (row (dualDeriv d) ∘ u) = (d.toMatrix (D K E ∘ u)).transpose := rfl
    rw [he,he,Matrix.det_transpose,Matrix.det_transpose]
    exact determinant_unit hi b c (frame_entries hb hc) (frame_entries hc hb) _
  apply related_prod
  intro i
  rw [pow_two,pow_two]
  have h := infinity_related hi (hp i) (hq i)
  exact related_mul h h

variable [Algebra K L] [Algebra E L] [IsScalarTower K E L] {s l : ℕ}

omit [DecidableEq ι] in
theorem chain_rule_base (b : Basis ι E (KaehlerDifferential K E)) {w : ι → E}
    (hw : ∀ i, b i = D K E (w i)) (δ : Derivation K L L) (z : E) :
    δ (algebraMap E L z) = ∑ i, algebraMap E L (dualDeriv b i z) * δ (algebraMap E L (w i)) := by
  have h := congrArg (KaehlerDifferential.map K K E L) (b.sum_repr (D K E z))
  simp only [map_sum,map_smul,hw,map_D] at h
  have H := congrArg δ.liftKaehlerDifferential h
  simp only [map_sum,← IsScalarTower.algebraMap_smul (R := E) L,
    map_smul,smul_eq_mul,Derivation.liftKaehlerDifferential_comp_D] at H
  exact H.symm

theorem volume_base_change (b : Basis ι E (KaehlerDifferential K E)) {w : ι → E}
    (hw : ∀ i, b i = D K E (w i))
    (d : Basis (Slots ι s l) L (KaehlerDifferential K L))
    (u : ι → E) (t : Fin s → L) (Z : Fin l → L) :
    volume d (algebraMap E L ∘ u) t Z =
      algebraMap E L (Matrix.of (row (dualDeriv b) ∘ u)).det *
      volume d (algebraMap E L ∘ w) t Z := by
  let M := (algebraMap E L).mapMatrix (Matrix.of (row (dualDeriv b) ∘ u))
  let P := Matrix.fromBlocks M 0 0 (1 : Matrix (Fin s ⊕ Fin l) (Fin s ⊕ Fin l) L)
  let δ := dualDeriv d
  let T := fun v => topMatrix δ (row δ ∘ (algebraMap E L ∘ v)) t Z
  have he : T u = P * T w := by
    ext i j
    rw [Matrix.mul_apply,Fintype.sum_sum_type]
    cases i with
    | inl i =>
      simp only [P,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
      exact chain_rule_base b hw (δ j) (u i)
    | inr i =>
      simp [P,Matrix.one_apply,T,topMatrix]
  change (T u).det = _ * (T w).det
  rw [he,Matrix.det_mul]
  unfold P
  rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one,
    RingHom.map_det]

/-- Unscaled product coordinates in a differential frame of the source.
The first block consists of pullbacks of local parameters on the base. -/
def productJacobian (d : Basis (Slots ι s l) L (KaehlerDifferential K L))
    (w : ι → L) (t : Fin s → L) (Z : Fin l → L) : L :=
  (Matrix.of (row (dualDeriv d) ∘ Sum.elim w (Sum.elim t Z))).det

theorem productJacobian_regular {A : Subring L}
    {d : Basis (Slots ι s l) L (KaehlerDifferential K L)}
    (hd : DifferentialFrame A d) {w : ι → L} {t : Fin s → L} {Z : Fin l → L}
    (hw : ∀ i, w i ∈ A) (ht : ∀ i, t i ∈ A) (hZ : ∀ i, Z i ∈ A) :
    productJacobian d w t Z ∈ A := by
  apply regular_det
  rintro (i|i|i) j
  · exact hd.1 _ (hw i) j
  · exact hd.1 _ (ht i) j
  · exact hd.1 _ (hZ i) j

theorem productJacobian_volume {g : C →+* L}
    (d : Basis (Slots ι s l) L (KaehlerDifferential K L))
    (w : ι → L) {t : Fin s → L} (Z : Fin l → L)
    (ht : ∀ i, ∃ v : Cˣ, t i = g v) :
    Related g (volume d w t Z) (productJacobian d w t Z) := by
  choose v hv using ht
  let A := Matrix.of (row (dualDeriv d) ∘ Sum.elim w (Sum.elim t Z))
  let m : Slots ι s l → L := Sum.elim (fun _ => 1)
    (Sum.elim (fun i => (t i)⁻¹) (fun _ => 1))
  have hm : topMatrix (dualDeriv d) (row (dualDeriv d) ∘ w) t Z =
      Matrix.of (fun i j => m i * A i j) := by
    ext i j
    rcases i with i|i|i <;> simp [m,A,topMatrix,logRow]
  have hi (i) : (t i)⁻¹ = g ↑(v i)⁻¹ :=
    inv_eq_of_mul_eq_one_right (by rw [hv,← map_mul,Units.mul_inv,map_one])
  refine ⟨∏ i, (v i)⁻¹,?_⟩
  rw [volume,hm,Matrix.det_mul_column,mul_comm]
  simp [Fintype.prod_sum_type,m,hi,Units.coe_prod,map_prod,A,productJacobian]

end RPH.LogForm
