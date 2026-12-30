module

public import RPH.OrderedFamilyProduct

@[expose] public section


/-! Omitting one independent lift identifies every product component
with a finite free algebra of rank (s+1)! N^s. -/
noncomputable section
open Polynomial
namespace RPH.Ordered.Family
variable {s N : ℕ} {R A B T : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing T]
  [Algebra R A] [Algebra R T] {p : R[X]} {ρ : Rˣ}

theorem Models.iso {F : Rule R s} {x : Fin s → A} {y : Fin s → T}
    (hx : Models F x) (hy : Models F y) :
    ∃ e : A ≃ₐ[R] T, ∀ i, e (x i) = y i := by
  obtain ⟨f,hf⟩ := (hx.lift T y hy.base).exists
  obtain ⟨g,hg⟩ := (hy.lift A x hx.base).exists
  exact ⟨AlgEquiv.ofAlgHom f g
    (hy.ext (fun i => by rw [AlgHom.comp_apply,hg,hf]; rfl))
    (hx.ext (fun i => by rw [AlgHom.comp_apply,hf,hg]; rfl)),hf⟩

theorem fixed_first {u v : Fin (s+1) → B} {b : B} (hb : IsUnit b)
    (hu : ∏ i, u i = b) (hv : ∏ i, v i = b) (h : ∀ i : Fin s, u i.succ = v i.succ) : u = v := by
  have hv' : IsUnit (∏ i, v i) := hv.symm ▸ hb
  have htail : IsUnit (∏ i : Fin s, v i.succ) :=
    IsUnit.prod_univ_iff.mpr fun i => IsUnit.prod_univ_iff.mp hv' i.succ
  funext i
  induction i using Fin.cases with
  | zero =>
    apply htail.mul_right_cancel
    rw [Fin.prod_univ_succ] at hu hv
    simp only [h] at hu
    exact hu.trans hv.symm
  | succ i => exact h i

theorem complete (hn : 0 < N) {b : B} (hb : IsUnit b) {w : Fin (s+1) → B}
    (hw : ∏ i, w i = b ^ N) {z : Fin s → B} (hz : ∀ i, z i ^ N = w i.succ) :
    ∃ y : Fin (s+1) → B, (∀ i, y i ^ N = w i) ∧ (∏ i, y i = b) ∧ ∀ i, y i.succ = z i := by
  have hu : IsUnit (∏ i, w i) := hw.symm ▸ hb.pow N
  have ht : IsUnit (∏ i, z i) :=
    IsUnit.prod_univ_iff.mpr fun i => (isUnit_pow_iff hn.ne').mp
      ((hz i).symm ▸ IsUnit.prod_univ_iff.mp hu i.succ)
  obtain ⟨c,hc⟩ := isUnit_iff_exists_inv.mp ht
  let y := Matrix.vecCons (b * c) z
  have he : ∏ i, y i = b := by
    rw [Fin.prod_univ_succ]
    change b * c * ∏ i, z i = b
    rw [mul_right_comm,mul_assoc,hc,mul_one]
  refine ⟨y,?_,he,fun i => rfl⟩
  exact congrFun (fixed_first (u := fun i => y i ^ N) (hb.pow N)
    (by rw [Finset.prod_pow,he]) hw hz)

theorem tail_models [Algebra A T] [IsScalarTower R A T]
    {x : Fin (s+1) → A} {y : Fin (s+1) → T}
    (hx : Models (Orders p (s+1)) x)
    (hz : Kummer.Represents (x ∘ Fin.succ) N (y ∘ Fin.succ))
    (hp : ∀ i, y i ^ N = algebraMap A T (x i)) (hprod : ∏ i, y i = algebraMap R T ρ.val) :
    Models (Product p (s+1) N ρ) y := by
  constructor
  · intro B _ _ f
    constructor
    · unfold Free
      have h : (fun i => (f ∘ y) i ^ N) = (f.comp (IsScalarTower.toAlgHom R A T)) ∘ x := by
        funext i
        rw [Function.comp_apply,← map_pow,hp]
        rfl
      rw [h]
      exact hx.points B _
    · simp only [Function.comp_apply,← map_prod,hprod,f.commutes]
  rintro B _ _ z ⟨h,hz'⟩
  obtain ⟨g,hg,hg'⟩ := hx.lift B (fun i => z i ^ N) h
  let _ := g.toRingHom.toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq (fun r => (g.commutes r).symm)
  obtain ⟨f,hf,hf'⟩ := hz.2 B (z ∘ Fin.succ) (fun i => (hg i.succ).symm)
  refine ⟨f.restrictScalars R,?_,?_⟩
  · exact congrFun (fixed_first (u := (f.restrictScalars R) ∘ y)
      (ρ.isUnit.map (algebraMap R B)) (by
        simp only [Function.comp_apply,← map_prod,hprod,AlgHom.commutes]) hz' hf)
  intro u hu
  have e : u.comp (IsScalarTower.toAlgHom R A T) = g := by
    apply hg'
    intro i
    change u (algebraMap A T (x i)) = z i ^ N
    rw [← hp,map_pow,hu]
  let v : T →ₐ[A] B := ⟨u.toRingHom,fun r => DFunLike.congr_fun e r⟩
  exact congrArg (AlgHom.restrictScalars R) (hf' v (fun i => hu i.succ))

theorem product_basis [Nontrivial R] (hm : p.Monic) (hd : p.natDegree = s+1)
    (hc : p.eval 0 = (-1 : R)^(s+1) * ρ.val ^ N) (hn : 0 < N) (hN : IsUnit (N : R))
    {y : Fin (s+1) → T} (hy : Models (Product p (s+1) N ρ) y) :
    Nonempty (Module.Basis (Fin ((s+1).factorial * N ^ s)) R T) := by
  have hu : IsUnit (p.eval 0) := by
    rw [hc]
    exact (isUnit_one.neg.pow _).mul (ρ.isUnit.pow N)
  obtain ⟨A,_,_,_,x,hx,⟨b⟩,_⟩ := exists_ordering hm hd
  obtain ⟨D,_,_,_,z,hz,⟨c⟩,_⟩ := powers (x ∘ Fin.succ) (fun _ => free_unit hx hu _)
    hn (by simpa using hN.map (algebraMap R A))
  let _ := ((algebraMap A D).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A D := IsScalarTower.of_algebraMap_eq' rfl
  let j := IsScalarTower.toAlgHom R A D
  obtain ⟨u,h1,h2,h3⟩ := complete hn (ρ.isUnit.map (algebraMap R D))
    (roots_product hc ((ordering hx).points D j)) hz.1
  have hrep : Kummer.Represents (x ∘ Fin.succ) N (u ∘ Fin.succ) := by
    rw [show u ∘ Fin.succ = z from funext h3]
    exact hz
  obtain ⟨e,_⟩ := (tail_models (ρ := ρ) (ordering hx) hrep h1 h2).iso hy
  obtain ⟨d⟩ := tower_basis b c
  exact ⟨d.map e.toLinearEquiv⟩

end RPH.Ordered.Family
