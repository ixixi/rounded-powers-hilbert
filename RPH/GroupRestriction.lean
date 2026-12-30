module

public import RPH.JointDirect

@[expose] public section


/-! Simultaneous restriction from a larger ground field. A polynomial
which splits over that field is fixed pointwise on restriction. -/
noncomputable section
open Polynomial Equiv
open scoped Classical
namespace RPH.Joint
variable {K L I : Type} [Field K] [Field L]

theorem fixed_split (P : K[X]) (hs : P.Splits) (σ : Absolute K) :
    rootAction P σ = 1 := by
  ext x
  obtain ⟨hn,he⟩ := mem_rootSet.mp x.property
  rw [← eval_map_algebraMap] at he
  obtain ⟨a,ha⟩ := hs.mem_range_of_isRoot hn (i := algebraMap K (AlgebraicClosure K)) he
  change σ x.val = x.val
  rw [← ha,σ.commutes]

theorem root_transport (f : K →+* L)
    (u : AlgebraicClosure K →+* AlgebraicClosure L)
    (hu : ∀ a, u (algebraMap K _ a) = algebraMap L _ (f a)) (P : K[X]) :
    ∃ e : RootSpace P ≃ RootSpace (P.map f), ∀ x, (e x).val = u x.val := by
  let _ := f.toAlgebra
  let v : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := ⟨u,hu⟩
  have he : v '' P.rootSet (AlgebraicClosure K) = (P.map f).rootSet (AlgebraicClosure L) := by
    rw [(IsAlgClosed.splits (P.map (algebraMap K (AlgebraicClosure K)))).image_rootSet v]
    exact (rootSet_map (T := L) (R := AlgebraicClosure L) P).symm
  let g : RootSpace P → RootSpace (P.map f) :=
    fun x => ⟨v x.val,he ▸ Set.mem_image_of_mem v x.property⟩
  have hb : Function.Bijective g := by
    refine ⟨fun _ _ h => Subtype.ext (v.injective (congrArg Subtype.val h)),fun y => ?_⟩
    obtain ⟨x,hx,hxy⟩ := (show y.val ∈ v '' P.rootSet (AlgebraicClosure K) from he.symm ▸ y.property)
    exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩
  exact ⟨Equiv.ofBijective g hb,fun _ => rfl⟩

theorem restrict_permutations (P : I → K[X]) (f : K →+* L) :
    ∃ e : ∀ i, RootSpace (P i) ≃ RootSpace ((P i).map f),
      ∀ τ : Absolute L, ∃ σ : Absolute K, ∀ i,
        (e i).permCongr (rootAction (P i) σ) = rootAction ((P i).map f) τ := by
  let _ := f.toAlgebra
  let u : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := u.toRingHom.toAlgebra
  let _ : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L) :=
    IsScalarTower.of_algebraMap_eq (fun v => (u.commutes v).symm)
  choose e he using fun i => root_transport f u.toRingHom u.commutes (P i)
  refine ⟨e,fun τ => ?_⟩
  let ρ := τ.restrictScalars K
  let σ : Absolute K := ρ.restrictNormal (AlgebraicClosure K)
  have hσ (x) : u (σ x) = τ (u x) := ρ.restrictNormal_commutes _ x
  refine ⟨σ,fun i => ?_⟩
  ext x
  obtain ⟨z,rfl⟩ := (e i).surjective x
  rw [Equiv.permCongr_apply,Equiv.symm_apply_apply,he]
  change u (σ z.val) = τ (e i z).val
  rw [he]
  exact hσ _

end RPH.Joint
