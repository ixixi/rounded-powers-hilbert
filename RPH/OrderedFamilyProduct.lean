module

public import RPH.OrderedFamilyCharts

@[expose] public section


/-! Cutting out the prescribed-product components and their points over
arbitrary rings. Adjusting the first coordinate realizes the specified
product over the full space of lifts. -/
noncomputable section
open Polynomial
namespace RPH.Ordered.Family
variable {s N : ℕ} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] {p : R[X]} {ρ : Rˣ} {x : Fin s → A}

theorem roots_product (hc : p.eval 0 = (-1 : R)^s * ρ.val ^ N)
    {φ : R →+* B} {w : Fin s → B} (h : Orders p s φ w) :
    ∏ i, w i = (φ ρ.val) ^ N := by
  have he := congrArg φ hc
  unfold Orders at h
  rw [← eval_map_apply,h,eval_prod] at he
  simp only [map_zero,eval_sub,eval_X,eval_C,zero_sub,Finset.prod_neg,
    Finset.card_univ,Fintype.card_fin,map_mul,map_pow,map_neg,map_one] at he
  exact ((isUnit_one.neg).pow s).mul_left_cancel he

theorem product_quotient (hx : Models (Free p s N) x) (I : Ideal A)
    (hI : ∀ (B : Type) [CommRing B] (f : A →+* B), I ≤ RingHom.ker f ↔
      ∏ i, f (x i) = f (algebraMap R A ρ.val)) :
    Models (Product p s N ρ) ((Ideal.Quotient.mkₐ R I) ∘ x) := by
  let π := Ideal.Quotient.mkₐ R I
  constructor
  · intro B _ _ f
    let u := f.comp π
    refine ⟨hx.points B u,?_⟩
    change (∏ i, u (x i)) = algebraMap R B ρ.val
    rw [← u.commutes ρ.val]
    apply (hI B u.toRingHom).mp
    intro a ha
    change f (Ideal.Quotient.mk I a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]
  rintro B _ _ z ⟨hz,h⟩
  obtain ⟨f,hf,hf'⟩ := hx.lift B z hz
  have hi : I ≤ RingHom.ker f.toRingHom := by
    apply (hI B f.toRingHom).mpr
    change (∏ i, f (x i)) = f (algebraMap R A ρ.val)
    simp only [hf,f.commutes,h]
  let g := Ideal.Quotient.liftₐ I f (fun _ ha => hi ha)
  have hg : g.comp π = f := Ideal.Quotient.liftₐ_comp I f _
  refine ⟨g,fun i => (DFunLike.congr_fun hg (x i)).trans (hf i),?_⟩
  intro u hu
  apply Ideal.Quotient.algHom_ext R
  exact (hf' (u.comp π) hu).trans hg.symm

theorem adjust (hs : 0 < s) (hn : 0 < N) (r : Aˣ) (h : ∏ i, x i ^ N = r.val ^ N) :
    ∃ y : Fin s → A, (∀ i, y i ^ N = x i ^ N) ∧ ∏ i, y i = r.val := by
  rw [Finset.prod_pow] at h
  have hi : IsUnit (∏ i, x i) := (isUnit_pow_iff hn.ne').mp (h.symm ▸ r.isUnit.pow N)
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp hi
  let t := r.val * z
  have ht : t ^ N = 1 := by
    unfold t
    rw [mul_pow,← h,← mul_pow,hz,one_pow]
  let j : Fin s := ⟨0,hs⟩
  refine ⟨fun i => x i * (if i = j then t else 1),?_,?_⟩
  · intro i
    rw [mul_pow]
    split <;> simp [ht]
  · rw [Finset.prod_mul_distrib,Finset.prod_ite_eq',ite_eq_left (Finset.mem_univ _)]
    unfold t
    rw [mul_left_comm,hz,mul_one]

theorem product [Nontrivial R] (hm : p.Monic) (hd : p.natDegree = s) (hs : p.Separable)
    (hpos : 0 < s) (hc : p.eval 0 = (-1 : R)^s * ρ.val ^ N) (hn : 0 < N)
    (hN : IsUnit (N : R)) :
    ∃ (B : Type) (_ : CommRing B) (_ : Nontrivial B) (_ : Algebra R B)
      (y : Fin s → B), Models (Product p s N ρ) y ∧ Module.Finite R B ∧ Algebra.Etale R B := by
  have hu : IsUnit (p.eval 0) := by
    rw [hc]
    exact (isUnit_one.neg.pow s).mul (ρ.isUnit.pow N)
  obtain ⟨A,_,_,_,x,hx,⟨b⟩,he⟩ := free hm hd hs hu hn hN
  let r := Units.map (algebraMap R A).toMonoidHom ρ
  have hh : ∏ i, x i ^ N = r.val ^ N := roots_product hc hx.base
  obtain ⟨I,ht,hf,hI⟩ := product_component x r hh (by simpa using hN.map (algebraMap R A))
  have hy := product_quotient (ρ := ρ) hx I hI
  obtain ⟨y,h1,h2⟩ := adjust hpos hn r hh
  have hz : Product p s N ρ (algebraMap R A) y := by
    refine ⟨?_,h2⟩
    unfold Free
    rw [show (fun i => y i ^ N) = (fun i => x i ^ N) from funext h1]
    exact hx.base
  obtain ⟨f,_⟩ := (hy.lift A y hz).exists
  have := Module.Finite.of_basis b
  exact ⟨A ⧸ I,inferInstance,f.toRingHom.domain_nontrivial,inferInstance,_,hy,
    Module.Finite.trans A _,Algebra.Etale.comp R A _⟩

end RPH.Ordered.Family
