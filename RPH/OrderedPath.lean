module

public import RPH.OrderedFamilyEquations
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UnitInterval

@[expose] public section


/-! Evaluation along a path of labelled lifts. The subalgebra of elements
with continuous evaluation is closed under inversion of ambient units.
The defining equations descend to this subalgebra in all three families. -/
noncomputable section
open Polynomial
open scoped unitInterval
namespace RPH.Ordered.Family
variable {s N : ℕ} {D A : Type} [CommRing D] [CommRing A] [Algebra D A]
  {p : D[X]} {ρ : Dˣ} {x : Fin s → A} {F : Rule D s}
  {φ : I → D →+* ℂ} {y : I → Fin s → ℂ}

theorem orders_subalgebra (S : Subalgebra D A) {z : Fin s → S}
    (h : Orders p s (algebraMap D A) (S.val ∘ z)) :
    Orders p s (algebraMap D S) z := by
  apply Polynomial.map_injective S.val.toRingHom Subtype.val_injective
  have he : S.val.toRingHom.comp (algebraMap D S) = algebraMap D A := RingHom.ext S.val.commutes
  rw [map_map,he,Polynomial.map_prod]
  simp only [Polynomial.map_sub,map_X,map_C]
  exact h

theorem Models.continuous_along (hx : Models F x)
    (hφ : ∀ d, Continuous fun u => φ u d) (hy : ∀ i, Continuous fun u => y u i)
    (f : ∀ u, Fiber A (φ u)) (hf : ∀ u i, (f u).val (x i) = y u i)
    (descend : ∀ (S : Subalgebra D A), (∀ a b : A, a ∈ S → a * b = 1 → b ∈ S) →
      ∀ z : Fin s → S, F (algebraMap D A) (S.val ∘ z) → F (algebraMap D S) z)
    (a : A) : Continuous fun u => (f u).val a := by
  let S : Subalgebra D A := {
    carrier := { b | Continuous fun u => (f u).val b }
    mul_mem' := by
      intro b c hb hc
      simp only [Set.mem_ofPred_eq,map_mul] at *
      exact hb.mul hc
    add_mem' := by
      intro b c hb hc
      simp only [Set.mem_ofPred_eq,map_add] at *
      exact hb.add hc
    one_mem' := by simp; exact continuous_const
    zero_mem' := by simp; exact continuous_const
    algebraMap_mem' := by
      intro d
      have hd (u : I) : (f u).val (algebraMap D A d) = φ u d :=
        DFunLike.congr_fun (f u).property d
      simpa only [Set.mem_ofPred_eq,hd] using hφ d }
  have inv (b c : A) (hb : b ∈ S) (h : b * c = 1) : c ∈ S := by
    have eq (u : I) : (f u).val b * (f u).val c = 1 := by rw [← map_mul,h,map_one]
    have hi (u : I) : ((f u).val b)⁻¹ = (f u).val c := inv_eq_of_mul_eq_one_right (eq u)
    change Continuous fun u => (f u).val b at hb
    change Continuous fun u => (f u).val c
    simpa only [Pi.inv_def,hi] using hb.inv₀ (fun u => left_ne_zero_of_mul_eq_one (eq u))
  have hmem (i) : x i ∈ S := by
    change Continuous fun u => (f u).val (x i)
    simpa only [hf] using hy i
  let z : Fin s → S := fun i => ⟨x i,hmem i⟩
  obtain ⟨g,hg,_⟩ := hx.lift S z (descend S inv z hx.base)
  have hg' : S.val.comp g = AlgHom.id D A := by
    apply hx.ext
    intro i
    rw [AlgHom.comp_apply,hg]
    rfl
  have eq : (g a).val = a := DFunLike.congr_fun hg' a
  exact show a ∈ S from eq ▸ (g a).property

theorem path_idempotent (f : ∀ u, Fiber A (φ u))
    (hc : ∀ a, Continuous fun u => (f u).val a) {e : A} (he : IsIdempotentElem e) :
    (f 0).val e = (f 1).val e := by
  let Z : Finset ℂ := {0,1}
  have hZ (u : I) : (f u).val e ∈ Z := by
    simpa [Z] using IsIdempotentElem.iff_eq_zero_or_one.mp (he.map (f u).val)
  let ψ : I → Z := fun u => ⟨_,hZ u⟩
  exact congrArg Subtype.val ((inferInstance : PreconnectedSpace I).constant
    (f := ψ) (x := 0) (y := 1) ((hc e).subtype_mk hZ))

theorem free_subalgebra (S : Subalgebra D A) {z : Fin s → S}
    (h : Free p s N (algebraMap D A) (S.val ∘ z)) :
    Free p s N (algebraMap D S) z := by
  apply orders_subalgebra S (z := fun i => z i ^ N)
  simpa only [Free,Function.comp_def,map_pow] using h

theorem free_path_continuous (hx : Models (Free p s N) x)
    (hφ : ∀ d, Continuous fun u => φ u d) (hy : ∀ i, Continuous fun u => y u i)
    (f : ∀ u, Fiber A (φ u)) (hf : ∀ u i, (f u).val (x i) = y u i) (a : A) :
    Continuous fun u => (f u).val a :=
  hx.continuous_along hφ hy f hf (fun S _ _ h => free_subalgebra S h) a

theorem product_path_continuous (hx : Models (Product p s N ρ) x)
    (hφ : ∀ d, Continuous fun u => φ u d) (hy : ∀ i, Continuous fun u => y u i)
    (f : ∀ u, Fiber A (φ u)) (hf : ∀ u i, (f u).val (x i) = y u i) (a : A) :
    Continuous fun u => (f u).val a := by
  apply hx.continuous_along hφ hy f hf _ a
  intro S _ z h
  refine ⟨free_subalgebra S h.1,?_⟩
  apply Subtype.val_injective
  change S.val (∏ i, z i) = S.val (algebraMap D S ρ.val)
  rw [map_prod,S.val.commutes]
  exact h.2

theorem pair_path_continuous (hx : Models (Pair p s N) x)
    (hφ : ∀ d, Continuous fun u => φ u d) (hy : ∀ i, Continuous fun u => y u i)
    (f : ∀ u, Fiber A (φ u)) (hf : ∀ u i, (f u).val (x i) = y u i) (a : A) :
    Continuous fun u => (f u).val a := by
  apply hx.continuous_along hφ hy f hf _ a
  rintro S inv z ⟨w,hw,hr⟩
  have mem (i) : w i ∈ S := by
    let u := (S.val ∘ z) i ^ N
    have hu : u ∈ S := S.pow_mem (z i).property N
    have he : u * (w i - u) = 1 := by
      have h : u ^ 2 + (-(w i) * u + 1) = 0 := hr i
      linear_combination -h
    simpa only [sub_add_cancel] using S.add_mem (inv _ _ hu he) hu
  let v : Fin s → S := fun i => ⟨w i,mem i⟩
  refine ⟨v,orders_subalgebra S (z := v) hw,fun i => ?_⟩
  have hi : Function.Injective S.val := Subtype.val_injective
  apply hi
  simp only [map_add,map_pow,map_neg,map_mul,map_one,map_zero]
  exact hr i

end RPH.Ordered.Family
