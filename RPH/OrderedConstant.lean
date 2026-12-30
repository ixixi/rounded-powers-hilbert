module

public import RPH.OrderedOrbit
public import RPH.LocalPermutationApply

@[expose] public section


/-! An algebraic Laurent function over a fixed prefix has constant
value on every path along which that prefix is fixed. -/
noncomputable section
open Polynomial
open scoped Classical unitInterval
namespace RPH.Ordered
open FreeClosure
variable {s d : ℕ} {K R : Type} [Field K] [CommRing R] [Algebra ℂ R] [Algebra ℂ K]

theorem constant (e : K ≃+* ℂ) (F : I → R →ₐ[ℂ] K)
    (c : Fin d → R) (hi : AlgebraicIndependent ℂ (F 0 ∘ c))
    (hf : ∀ t, F t ∘ c = F 0 ∘ c) (p : R) (hp : Over c p)
    (hu : Continuous fun t => e (F t p)) : F 0 p = F 1 p := by
  let a := MvPolynomial.aeval (R := ℂ) (F 0 ∘ c)
  let _ := (MvPolynomial.aeval (R := ℂ) c).toAlgebra
  obtain ⟨P,hP,h⟩ := hp
  let Q := P.map a.toRingHom
  have hQ : Q ≠ 0 := (Polynomial.map_ne_zero_iff (algebraicIndependent_iff_injective_aeval.mp hi)).mpr hP
  have hh (t : I) : (Q.map e.toRingHom).IsRoot (e (F t p)) := by
    change (Q.map e.toRingHom).eval (e.toRingHom (F t p)) = 0
    rw [eval_map_apply]
    let v := MvPolynomial.aeval (R := ℂ) c
    have he : (F t).toRingHom.comp v.toRingHom = a.toRingHom := by
      have hg := mapped_eval (F t) c
      rw [hf t] at hg
      exact congrArg AlgHom.toRingHom hg
    unfold Q
    rw [eval_map,← he]
    change e.toRingHom (P.eval₂ ((F t).toRingHom.comp v.toRingHom) ((F t).toRingHom p)) = 0
    rw [← hom_eval₂]
    change e.toRingHom (F t (aeval p P)) = 0
    rw [h,map_zero,map_zero]
  let Z := (Q.map e.toRingHom).roots.toFinset
  have hZ (t : I) : e (F t p) ∈ Z := Multiset.mem_toFinset.mpr
    ((mem_roots ((Polynomial.map_ne_zero_iff e.injective).mpr hQ)).mpr (hh t))
  let ψ : I → Z := fun t => ⟨_,hZ t⟩
  have hd : DiscreteTopology ↥Z := inferInstance
  exact e.injective (congrArg Subtype.val ((inferInstance : PreconnectedSpace I).constant
    (f := ψ) (x := 0) (y := 1) (hu.subtype_mk hZ)))


theorem laurent_continuous (e : K ≃+* ℂ) (F : I → A s →ₐ[ℂ] K)
    (h : ∀ i : Fin s, Continuous fun t => e (F t (Y i))) (p : A s) :
    Continuous fun t => e (F t p) := by
  let j := algebraMap (Params s ℂ) (A s)
  have H (q : Params s ℂ) : Continuous fun t => e (F t (j q)) := by
    induction q using MvPolynomial.induction_on with
    | C a =>
      change Continuous fun t => e (F t (algebraMap ℂ (A s) a))
      simp only [AlgHom.commutes]
      exact continuous_const
    | add p q hp hq =>
      simp only [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      simp only [map_mul]
      exact hp.mul (h i)
  obtain ⟨⟨u,v⟩,he⟩ := IsLocalization.surj (Submonoid.powers (den s)) p
  change p * j v.val = j u at he
  have hu (t : I) : e (F t (j v.val)) ≠ 0 :=
    (((IsLocalization.map_units (A s) v).map (F t)).map e).ne_zero
  convert (H u).div (H v.val) hu using 1
  funext t
  exact (eq_div_iff (hu t)).mpr (by rw [← map_mul,← map_mul,he])
end RPH.Ordered
