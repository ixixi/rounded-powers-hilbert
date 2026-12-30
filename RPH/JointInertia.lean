module

public import RPH.JointLift

@[expose] public section

/-! A lift of a root permutation fixing each separably specialized factor. -/
noncomputable section
open Polynomial Equiv RPH.Labels RPH.Ordering
open scoped Classical
namespace RPH.Joint

variable {R D K : Type} [CommRing R] [Field D] [Field K] [Algebra R D]
  [IsDomain R] [IsFractionRing R D]

omit [IsDomain R] [IsFractionRing R D] in
theorem integral_roots
    (f : R →+* K) {φ : Points R D →+* AlgebraicClosure K}
    (hφ : φ.comp (algebraMap R (Points R D)) = (algebraMap K _).comp f)
    {P : R[X]} (hm : P.Monic) (hg : (P.map (algebraMap R D)).Separable)
    (hs : (P.map f).Separable) :
    ∃ b : RootSpace (P.map (algebraMap R D)) → Points R D,
      (∀ x, (b x).val = x.val) ∧ Function.Injective (φ ∘ b) := by
  let p := P.map (algebraMap R D)
  have hv (x : RootSpace p) : aeval x.val P = 0 := by
    rw [← aeval_map_algebraMap D]
    exact aeval_eq_zero_of_mem_rootSet x.property
  let b : RootSpace p → Points R D := fun x => ⟨x.val, show IsIntegral R _ from ⟨P,hm,hv x⟩⟩
  have hi : Function.Injective b := fun _ _ h => Subtype.ext (congrArg (fun v : Points R D => v.val) h)
  have hc : Fintype.card (RootSpace p) = P.natDegree :=
    (card_rootSet_eq_natDegree hg (IsAlgClosed.splits _)).trans (hm.natDegree_map _)
  have hx (j : RootSpace (P.map f)) : ∃ i, φ (b i) = j.val := by
    apply lift_root φ (hm.map (algebraMap R (Points R D))) hi
      (fun i => Ordering.eval_zero (hv i))
    · rw [hm.natDegree_map,hc]
    · rw [map_map,hφ,← eval₂_eq_eval_map,← eval₂_map]
      exact aeval_eq_zero_of_mem_rootSet j.property
  choose u hu using hx
  have hb : Function.Bijective u := (Fintype.bijective_iff_injective_and_card u).mpr
    ⟨fun i j h => Subtype.ext (by rw [← hu i, ← hu j, h]),
      (card_rootSet_eq_natDegree hs (IsAlgClosed.splits _)).trans
        ((hm.natDegree_map _).trans hc.symm)⟩
  refine ⟨b,fun _ => rfl,?_⟩
  intro i j e
  obtain ⟨i,rfl⟩ := hb.2 i
  obtain ⟨j,rfl⟩ := hb.2 j
  apply congrArg u
  exact Subtype.ext ((hu i).symm.trans (e.trans (hu j)))

theorem inertia [CharZero D] [CharZero K] [IsIntegrallyClosed R]
    (f : R →+* K) (s : K →+* R) (hl : ∀ a, f (s a) = a)
    (ρ : R ≃+* R) (hf : ∀ a, f (ρ a) = f a)
    {I : Type} [Fintype I] (P : I → R[X]) (hm : ∀ i, (P i).Monic)
    (hg : ∀ i, ((P i).map (algebraMap R D)).Separable)
    (hs : ∀ i, ((P i).map f).Separable) (hp : ∀ i, (P i).map ρ.toRingHom = P i) :
    ∃ σ : AlgebraicClosure D ≃+* AlgebraicClosure D,
      (∀ a, σ (algebraMap R (AlgebraicClosure D) a) = algebraMap R _ (ρ a)) ∧
      ∀ i, ∀ x : RootSpace ((P i).map (algebraMap R D)), σ x.val = x.val := by
  let A := AlgebraicClosure D
  let r : D ≃+* D := IsFractionRing.ringEquivOfRingEquiv ρ
  let τ := IsAlgClosure.equivOfEquiv A A r
  have hτ (a : R) : τ (algebraMap R A a) = algebraMap R A (ρ a) := by
    rw [IsScalarTower.algebraMap_eq R D A,RingHom.comp_apply,RingHom.comp_apply,
      IsAlgClosure.equivOfEquiv_algebraMap]
    exact congrArg (algebraMap D A) (IsFractionRing.ringEquivOfRingEquiv_algebraMap ρ a)
  have hτ' : (algebraMap R A).comp ρ.toRingHom = τ.toRingHom.comp (algebraMap R A) :=
    RingHom.ext fun a => (hτ a).symm
  let t : Points R D →+* Points R D :=
    (τ.toRingHom.comp (integralClosure R A).val.toRingHom).codRestrict
      (integralClosure R A) (fun x => IsIntegral.map_of_comp_eq _ _ hτ'
        (show IsIntegral R x.val from x.property))
  have ht (x : Points R D) : (t x).val = τ x.val := rfl
  have : FaithfulSMul R (Points R D) := by
    apply (faithfulSMul_iff_algebraMap_injective ..).mpr
    intro a b h
    have he : algebraMap R A a = algebraMap R _ b := congrArg Subtype.val h
    rw [IsScalarTower.algebraMap_eq R D A] at he
    exact (IsFractionRing.injective R D) ((algebraMap D A).injective he)
  obtain ⟨φ,hφ⟩ := extend_eval (B := Points R D) f s hl
  have hh : (φ.comp t).comp (algebraMap R (Points R D)) = φ.comp (algebraMap R _) := by
    ext a
    have he : t (algebraMap R (Points R D) a) = algebraMap R _ (ρ a) :=
      Subtype.ext (hτ a)
    rw [RingHom.comp_apply,RingHom.comp_apply,he,← RingHom.comp_apply,hφ]
    simp [hf]
  choose b hb hi using fun i => integral_roots f hφ (hm i) (hg i) (hs i)
  let B i := RootSpace ((P i).map (algebraMap R D))
  have aux (i) (x : B i) : ∃ y, t (b i x) = b i y := by
    have hx := aeval_eq_zero_of_mem_rootSet x.property
    rw [aeval_map_algebraMap] at hx
    have he := map_aeval_eq_aeval_map hτ' (P i) x.val
    rw [hp,hx,map_zero] at he
    let y : B i := ⟨τ x.val,mem_rootSet.mpr ⟨(hg i).ne_zero,by
      rw [aeval_map_algebraMap]
      exact he.symm⟩⟩
    exact ⟨y,Subtype.ext (by rw [ht,hb,hb])⟩
  obtain ⟨γ,hγ⟩ := compare_tuple φ (φ.comp t) hh
    (fun x : Σ i, B i => b x.1 x.2) (by
      rintro σ ⟨i,x⟩
      refine ⟨⟨i,rootAction _ σ x⟩,Subtype.ext ?_⟩
      change σ (b i x).val = (b i _).val
      rw [hb,hb]; rfl) (by
      rintro ⟨i,x⟩
      obtain ⟨y,hy⟩ := aux i x
      exact ⟨⟨i,y⟩,congrArg φ hy⟩)
  refine ⟨τ.trans γ.symm.toRingEquiv,fun a => ?_,fun i x => ?_⟩
  · rw [RingEquiv.trans_apply,hτ]
    exact γ.symm.commutes' _
  · obtain ⟨y,hy⟩ := aux i x
    let z := rootAction _ γ x
    have hz : act γ (b i x) = b i z := Subtype.ext (by
      change γ (b i x).val = (b i z).val
      rw [hb,hb]; rfl)
    have he : z = y := hi i (show φ (b i z) = φ (b i y) by
      rw [← hz,← hy]
      exact hγ ⟨i,x⟩)
    have eq : (t (b i x)).val = γ (b i x).val :=
      congrArg Subtype.val (hy.trans ((congrArg (b i) he.symm).trans hz.symm))
    rw [ht,hb] at eq
    rw [RingEquiv.trans_apply,eq]
    exact γ.symm_apply_apply _

end RPH.Joint
