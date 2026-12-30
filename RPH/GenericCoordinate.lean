module

public import RPH.GenericBack
public import RPH.ConstantFields
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

@[expose] public section


/-! Independence and generation of the field of recovered coordinates. -/
noncomputable section
open NumberField Filter Module RPH.Projection RPH.GenericBack RPH.Constants IntermediateField
open scoped Classical
namespace RPH.GenericCoordinate
variable {k p l : ℕ} {K F A R : Type} [Field K] [NumberField K]
    [Field F] [Field A] [CommRing R] {W : Submodule K (Fin k → K)}

theorem project_sum {ι : Type} [Fintype ι] (P : Split W p l) (φ : K →+* R)
    (v : ι → Fin k → K) (y : ι → R) (j : Fin p) :
    (∑ i, φ (P.π (Pi.single i 1) j) * (∑ t, φ (v t i) * y t)) =
      ∑ t, φ (P.π (v t) j) * y t := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs =>
    arg 2
    ext t
    rw [pi_coordinates]
  simp only [map_sum,map_mul,Finset.sum_mul,mul_assoc]

theorem projected (P : Split W p l) (φ : K →+* R)
    (y : Fin p → R) (z : Fin l → R) (j : Fin p) :
    (∑ i, φ (P.π (Pi.single i 1) j) * recover P φ y z i) = y j := by
  have e (v : (Fin p → K) × (Fin l → K)) : P.π (undo P v) = v.1 :=
    congrArg Prod.fst (LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _ P.pair) v)
  simp only [recover,mul_add,Finset.sum_add_distrib]
  rw [project_sum P φ (fun i => undo P (Pi.single i 1,0)) y,
      project_sum P φ (fun i => undo P (0,Pi.single i 1)) z]
  simp only [e,Pi.zero_apply,map_zero,zero_mul,Finset.sum_const_zero,add_zero]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [Ne.symm hi]
  · simp

theorem picked (P : Split W p l) (φ : K →+* R)
    (y : Fin p → R) (z : Fin l → R) (j : Fin l) :
    recover P φ y z (P.pick j) = z j := by
  have e (v : (Fin p → K) × (Fin l → K)) : undo P v (P.pick j) = v.2 j :=
    congrArg (fun t : (Fin p → K) × (Fin l → K) => t.2 j)
      (LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _ P.pair) v)
  simp only [recover,e,Pi.zero_apply,map_zero,zero_mul,Finset.sum_const_zero,zero_add]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [Ne.symm hi]
  · simp

def free (F : Type) [Field F] (l : ℕ) (i : Fin l) : Functions l F := pol (MvPolynomial.X i)

theorem free_indep (F : Type) [Field F] (l : ℕ) :
    AlgebraicIndependent F (free F l) := by
  rw [algebraicIndependent_iff_injective_aeval]
  have e : (MvPolynomial.aeval (free F l) : Params l F →ₐ[F] Functions l F).toRingHom =
      algebraMap (Params l F) (Functions l F) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change MvPolynomial.aeval (free F l) (MvPolynomial.C c) = _
      rw [MvPolynomial.aeval_C]; rfl
    · intro i
      change MvPolynomial.aeval (free F l) (MvPolynomial.X i : Params l F) = _
      rw [MvPolynomial.aeval_X]; rfl
  change Function.Injective ((MvPolynomial.aeval (free F l) : Params l F →ₐ[F] _).toRingHom)
  rw [e]
  exact IsFractionRing.injective _ _

theorem recovered_indep [Algebra F A] (P : Split W p l) (ρ : K →+* F)
    (b : Fin p → F) (Y : Fin p → A) (Z : Fin l → A)
    (h : AlgebraicIndependent F (Sum.elim Y Z)) :
    AlgebraicIndependent F (recover P ((algebraMap F A).comp ρ)
      (fun j => Y j + algebraMap F A (b j)) Z) := by
  let T := MvPolynomial (Fin p ⊕ Fin l) F
  let g : Fin k → T := recover P (MvPolynomial.C.comp ρ)
    (fun j => MvPolynomial.X (.inl j) + MvPolynomial.C (b j)) (fun i => MvPolynomial.X (.inr i))
  let u : Params k F →+* T := MvPolynomial.eval₂Hom MvPolynomial.C g
  let q := recover P ((algebraMap F A).comp ρ) (fun j => Y j + algebraMap F A (b j)) Z
  let t : T →ₐ[F] A := MvPolynomial.aeval (Sum.elim Y Z)
  have ht : t.toRingHom.comp u = (MvPolynomial.aeval q : Params k F →ₐ[F] A).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [t,u,T]
    · intro i
      simp [t,u,g,q,recover,T]
  rw [algebraicIndependent_iff_injective_aeval]
  intro M N he
  have e : u M = u N := by
    apply algebraicIndependent_iff_injective_aeval.mp h
    exact (DFunLike.congr_fun ht M).trans (he.trans (DFunLike.congr_fun ht N).symm)
  apply MvPolynomial.funext_set (fun _ => Set.range ρ) (fun _ => Set.infinite_range_of_injective ρ.injective)
  intro x hx
  choose w hw using fun i => (show ∃ a, ρ a = x i from hx i (Set.mem_univ i))
  let r := Sum.elim (fun j => ρ (P.π w j) - b j) (fun j => ρ (w (P.pick j)))
  have hr : (MvPolynomial.eval r).comp u = MvPolynomial.eval x := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [u]
    · intro i
      have he' := (recover_apply P ρ w i).trans (hw i)
      simpa only [RingHom.comp_apply,u,MvPolynomial.eval₂Hom_X',MvPolynomial.eval_X,g,recover,
        MvPolynomial.eval_C,map_sum,map_mul,map_add,r,Sum.elim_inl,Sum.elim_inr,
        sub_add_cancel,Function.comp_apply] using! he'
  exact (DFunLike.congr_fun hr M).symm.trans
    ((congrArg (MvPolynomial.eval r) e).trans (DFunLike.congr_fun hr N))

variable [Algebra F A] [Algebra (Functions l F) A] [IsScalarTower F (Functions l F) A]

theorem free_mem (T : IntermediateField F A)
    (hZ : ∀ i, algebraMap (Functions l F) A (free F l i) ∈ T) (u : Functions l F) :
    algebraMap (Functions l F) A u ∈ T := by
  have hp (q : Params l F) : algebraMap (Functions l F) A (pol q) ∈ T := by
    induction q using MvPolynomial.induction_on with
    | C a =>
      change algebraMap (Functions l F) A (algebraMap F (Functions l F) a) ∈ T
      rw [← IsScalarTower.algebraMap_apply]
      exact IntermediateField.algebraMap_mem _ _
    | add p q hp hq =>
      rw [pol,map_add,map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [pol,map_mul,map_mul]; exact mul_mem hp (hZ i)
  obtain ⟨q,r,_,rfl⟩ := IsFractionRing.div_surjective (Params l F) u
  rw [map_div₀]
  exact div_mem (hp q) (hp r)

theorem recovered (P : Split W p l) (ρ : K →+* F) (b : Fin p → F) (Y : Fin p → A)
    (hy : AlgebraicIndependent (Functions l F) Y) :
    let B := Functions l F
    let X := recover P ((algebraMap B A).comp ((algebraMap F B).comp ρ))
      (fun j => Y j + algebraMap B A (algebraMap F B (b j)))
      (fun i => algebraMap B A (pol (MvPolynomial.X i)))
    AlgebraicIndependent F X ∧ ∀ x : A,
      x ∈ adjoin B (Set.range Y) ↔ x ∈ adjoin F (Set.range X) := by
  intro B X
  let U := adjoin B (Set.range Y)
  let V := adjoin F (Set.range X)
  let θ := (algebraMap B A).comp ((algebraMap F B).comp ρ)
  let Z := (algebraMap B A) ∘ free F l
  have hz := (free_indep F l).sumElim_comp hy
  have he : X = recover P ((algebraMap F A).comp ρ)
      (fun j => Y j + algebraMap F A (b j)) Z := by
    funext i
    simp only [X,recover,RingHom.comp_apply,← IsScalarTower.algebraMap_apply,Z,
      Function.comp_apply,free,B]
  have hx (i) : X i ∈ V := subset_adjoin F _ ⟨i,rfl⟩
  have hθ (a) : θ a ∈ V := by
    simp only [θ,RingHom.comp_apply,← IsScalarTower.algebraMap_apply,B]
    exact IntermediateField.algebraMap_mem _ _
  have hZ (i) : Z i ∈ V := by
    rw [← picked P θ (fun j => Y j + algebraMap B A (algebraMap F B (b j))) Z i]
    exact hx _
  have hB := free_mem V hZ
  have hY (j) : Y j ∈ V := by
    have h : Y j + algebraMap B A (algebraMap F B (b j)) ∈ V := by
      rw [← projected P θ (fun j => Y j + algebraMap B A (algebraMap F B (b j))) Z j]
      exact sum_mem fun i _ => mul_mem (hθ _) (hx i)
    have h' : algebraMap B A (algebraMap F B (b j)) ∈ V := hB _
    simpa only [add_sub_cancel_right] using V.sub_mem h h'
  have hX (i) : X i ∈ U := by
    apply add_mem
    · apply sum_mem
      intro j _
      apply mul_mem (IntermediateField.algebraMap_mem _ _)
      exact add_mem (subset_adjoin B _ ⟨j,rfl⟩) (IntermediateField.algebraMap_mem _ _)
    · exact sum_mem fun _ _ => mul_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.algebraMap_mem _ _)
  refine ⟨he.symm ▸ recovered_indep P ρ b Y Z hz,fun x => ⟨?_,?_⟩⟩
  · intro h
    induction h using IntermediateField.adjoin_induction with
    | mem _ hx => obtain ⟨i,rfl⟩ := hx; exact hY i
    | algebraMap a => exact hB a
    | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
    | inv _ _ h₁ => exact inv_mem h₁
    | mul _ _ _ _ h₁ h₂ => exact mul_mem h₁ h₂
  · intro h
    induction h using IntermediateField.adjoin_induction with
    | mem _ hx => obtain ⟨i,rfl⟩ := hx; exact hX i
    | algebraMap a =>
      rw [IsScalarTower.algebraMap_apply F B A]
      exact IntermediateField.algebraMap_mem _ _
    | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
    | inv _ _ h₁ => exact inv_mem h₁
    | mul _ _ _ _ h₁ h₂ => exact mul_mem h₁ h₂

end RPH.GenericCoordinate

