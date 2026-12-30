module

public import RPH.OrderedGeometricBase

@[expose] public section


/-! The localization of the actual geometric generic fibre, as an
affine pullback of the three maps to coefficient space. -/
noncomputable section
open scoped nonZeroDivisors TensorProduct
namespace RPH.Ordered.Geometric
variable {d s : ℕ} {A L T C : Type} [CommRing A] [IsDomain A] [Field L] [CharZero L]
    [Algebra A L] [IsFractionRing A L] [Field T] [Algebra T L] [CommRing C]

def Realizes (T L : Type) [Field T] [Field L] [Algebra T L] [Algebra A L]
    (a : Params s ℂ →+* A) (hd : d ≤ s) (r : Params s ℂ) (y : A →+* C) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra R L)
    (_ : IsFractionRing R L) (_ : Algebra T R) (_ : IsScalarTower T R L)
    (u : A →+* R) (j : Params d ℂ →+* T) (_ : Algebra (R ⊗[T] AlgebraicClosure T) C),
    (algebraMap R L).comp u = algebraMap A L ∧ Square (a.comp (first hd)) j u (algebraMap T R) ∧
    u (a r) ≠ 0 ∧ IsLocalization.Away (algebraMap R (R ⊗[T] AlgebraicClosure T) (u (a r))) C ∧
    y = (algebraMap (R ⊗[T] AlgebraicClosure T) C).comp
      ((algebraMap R (R ⊗[T] AlgebraicClosure T)).comp u)

omit [IsDomain A] [IsFractionRing A L] in
theorem Realizes.criterion {a : Params s ℂ →+* A} {hd : d ≤ s} {r : Params s ℂ}
    {y : A →+* C} (h : Realizes T L a hd r y) (D : Type) [CommRing D] [IsDomain D]
    [IsIntegrallyClosed D] [Algebra D C] [Algebra.Etale D C] [Module.Finite D C]
    [Nontrivial C] : GeometricField.RelClosed T L ↔ ConnectedSpace (PrimeSpectrum C) := by
  obtain ⟨R,_,_,_,_,_,_,u,j,_,_,_,hn,_,_⟩ := h
  exact open_iff T R L (AlgebraicClosure T) _ hn C D

def Reduction (T L : Type) [Field T] [Field L] [Algebra T L] [Algebra A L]
    (a : Params s ℂ →+* A) (hd : d ≤ s) (r : Params s ℂ) (p : Params s ℂ →+* ℂ) : Prop :=
  ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : IsIntegrallyClosed D)
    (C : Type) (_ : CommRing C) (_ : Nontrivial C) (_ : Algebra D C)
    (i : Params s ℂ →+* D) (y : A →+* C) (φ : D →+* ℂ),
    Realizes T L a hd r y ∧ Square a i y (algebraMap D C) ∧ IsUnit (i r) ∧
    Function.Injective φ ∧ φ.comp i = p ∧ Allows hd r i φ

theorem fraction_algebraic (j : Params d ℂ →+* T)
    (hj : letI := j.toAlgebra; IsFractionRing (Params d ℂ) T)
    (S : Type) [Field S] [Algebra T S] [Algebra.IsAlgebraic T S] :
    letI := ((algebraMap T S).comp j).toAlgebra
    Algebra.IsAlgebraic (Params d ℂ) S := by
  let _ := j.toAlgebra
  have : IsFractionRing (Params d ℂ) T := hj
  let _ := ((algebraMap T S).comp j).toAlgebra
  have : IsScalarTower (Params d ℂ) T S := IsScalarTower.of_algebraMap_eq' rfl
  exact ⟨fun x => (IsFractionRing.isAlgebraic_iff _ T S).mpr
    (Algebra.IsAlgebraic.isAlgebraic x)⟩

omit [CharZero L] in
theorem reduction_aux (a : Params s ℂ →+* A) (ha : Function.Injective a)
    (hd : d ≤ s) (r : Params s ℂ) (hr : r ≠ 0) (p : Params s ℂ →+* ℂ)
    (hp : Function.Injective p) (j : Params d ℂ →+* T)
    (hj : letI := j.toAlgebra; IsFractionRing (Params d ℂ) T)
    (h : (algebraMap A L).comp (a.comp (first hd)) = (algebraMap T L).comp j)
    (σ : AlgebraicClosure T →+* ℂ) (e : p.comp (first hd) = σ.comp ((algebraMap T _).comp j)) :
    Reduction T L a hd r p := by
  have hm : Function.Injective (first hd) := MvPolynomial.rename_injective _ (Fin.castLE_injective hd)
  obtain ⟨R,_,_,_,_,_,_,u,hu,hq⟩ := generic_square (a.comp (first hd)) (ha.comp hm) j hj h
  let S := AlgebraicClosure T
  let B := R ⊗[T] S
  let t := (algebraMap R B).comp u
  let j' := (algebraMap T S).comp j
  have hq' := hq.paste (tensor T R S)
  obtain ⟨b,hb,_,hq''⟩ := hq'.changeBase (remaining hd j')
  let k := freeze hd j'
  have he : b (k r) = algebraMap R B (u (a r)) := DFunLike.congr_fun hb r
  have hn : u (a r) ≠ 0 := by
    intro hz
    have hv := DFunLike.congr_fun hu (a r)
    rw [RingHom.comp_apply,hz,map_zero] at hv
    exact (map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr
      ((map_ne_zero_iff _ ha).mpr hr) hv.symm
  let D := Localization.Away (k r)
  let C := Localization.Away (b (k r))
  have hloc : IsLocalization.Away (algebraMap R B (u (a r))) C := by
    rw [← he]; infer_instance
  have : Nontrivial B := (Algebra.TensorProduct.includeLeft_injective (S := R)
    (algebraMap T S).injective).nontrivial
  have : Nontrivial C := (open_injective T R S _ hn C).nontrivial
  have halg := fraction_algebraic j hj S
  obtain ⟨φ,hφ,heφ⟩ := residual_point (D := D) hd r j' halg p hp hr σ e
  obtain ⟨hdom,hnorm⟩ := residual_normal hd r j' φ hφ
  obtain ⟨l,hl⟩ := localized b (k r) D C
  let _ := l.toAlgebra
  exact ⟨D,inferInstance,hdom,hnorm,C,inferInstance,inferInstance,inferInstance,
    (algebraMap _ D).comp k,(algebraMap B C).comp t,φ,
    ⟨R,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      u,j,inferInstance,hu,hq,hn,hloc,rfl⟩,hq''.paste hl,
    IsLocalization.Away.algebraMap_isUnit (k r),hφ,heφ,allows hd r j' φ⟩

end RPH.Ordered.Geometric
