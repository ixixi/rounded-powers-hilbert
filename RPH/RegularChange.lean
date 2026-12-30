module

public import RPH.RegularAffine

@[expose] public section


/-! Root algebras commute with extension to the geometric generic point. -/
noncomputable section
open scoped Classical TensorProduct
open Algebra.TensorProduct
namespace RPH.Kummer
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {s n : ℕ} {a : Fin s → R} {x : Fin s → A}

theorem baseChange (B : Type) [CommRing B] [Algebra R B] (h : Represents a n x) :
    Represents (algebraMap R B ∘ a) n (fun i => (1 : B) ⊗ₜ[R] x i) := by
  constructor
  · intro i
    change ((includeRight : A →ₐ[R] B ⊗[R] A) (x i))^n = _
    rw [← map_pow,h.1,AlgHom.commutes,Function.comp_apply,IsScalarTower.algebraMap_apply R B]
  intro D _ _ y hy
  let _ : Algebra R D := ((algebraMap B D).comp (algebraMap R B)).toAlgebra
  have : IsScalarTower R B D := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨f,hf,hf'⟩ := h.2 D y hy
  let g := lift (Algebra.ofId B D) f (fun _ _ => Commute.all _ _)
  have hg (z : A) : g (1 ⊗ₜ[R] z) = f z := by simp [g,lift_tmul]
  refine ⟨g,fun i => (hg _).trans (hf i),?_⟩
  intro k hk
  apply Algebra.TensorProduct.ext
  · exact AlgHom.ext fun b => (k.commutes b).trans (g.commutes b).symm
  · exact (hf' _ hk).trans (hf' _ (fun i => (hg _).trans (hf i))).symm

theorem any_chart [IsDomain R] (t : Lattice s →* Rˣ) (hx : Represents (parameters t) n x) :
    integral t n ↔ IsDomain A := by
  constructor
  · exact fun h => (AlgebraicGeometry.affine_isIntegral_iff _).mp (h A x hx)
  intro hd B _ _ y hy
  apply (AlgebraicGeometry.affine_isIntegral_iff _).mpr
  obtain ⟨f,hf,_⟩ := hy.2 A x hx.1
  obtain ⟨g,hg,_⟩ := hx.2 B y hy.1
  have hfg : f.comp g = AlgHom.id R A :=
    (hx.2 A x hx.1).unique (fun i => by rw [AlgHom.comp_apply,hg,hf]) (fun _ => rfl)
  have hgf : g.comp f = AlgHom.id R B :=
    (hy.2 B y hy.1).unique (fun i => by rw [AlgHom.comp_apply,hf,hg]) (fun _ => rfl)
  exact (AlgEquiv.ofAlgHom f g hfg hgf).toMulEquiv.isDomain A

end RPH.Kummer
