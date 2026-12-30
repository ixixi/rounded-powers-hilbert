module

public import RPH.SimplePrimeRank
public import RPH.WeightedTranslation

@[expose] public section


/-! Splitting off the affine variables and descending units through a scalar extension. -/
noncomputable section
open RPH.Laurent RPH.GenericTranslation RPH.GenericLaurent RPH.WeightedTranslation
open MvPolynomial AddMonoidAlgebra
namespace RPH.SimplePrime
variable {E : Type} [Field E] (τ : E →+* ℂ) {s l : ℕ}

def coeffMap (s l : ℕ) : E →+* Mixed s l :=
  C.comp ((algebraMap ℂ (Sparse.R s)).comp τ)

def extend (s l : ℕ) : RingOf E s l →+* Mixed s l :=
  evalRing (coeffMap τ s l) (fun u => C (torusMon ℂ 0 u)) X
    (by rw [torus_zero,map_one]) (fun a b => by rw [torus_mul,map_mul])

theorem extend_torus (u : Fin s → ℤ) : extend τ s l (torusMon E l u) = C (torusMon ℂ 0 u) :=
  eval_torus _ _ _ _ _ _

theorem extend_affine (j : Fin l) : extend τ s l (affineMon E s j) = X j :=
  eval_affine _ _ _ _ _ _

theorem extend_constant (x : E) :
    extend τ s l (algebraMap E _ x) = C (algebraMap ℂ (Sparse.R s) (τ x)) :=
  eval_constant _ _ _ _ _ _

def flattenT (s l : ℕ) : Sparse.R s →+* RingOf ℂ s l :=
  evalRing (algebraMap ℂ _) (torusMon ℂ l) 0 (torus_zero _ _ _) (torus_mul _ _)

def flatten (s l : ℕ) : Mixed s l →+* RingOf ℂ s l :=
  eval₂Hom (flattenT s l) (affineMon ℂ s)

theorem flatten_extend (v : Exponent s l) (a : E) :
    flatten s l (extend τ s l (single v a)) = single v (τ a) := by
  let u : Fin s → ℤ := ofLex (ofLex v).1
  let I : Fin l → ℕ := ofLex (ofLex v).2
  change flatten s l (extend τ s l (single (exponent u I) a)) = single (exponent u I) _
  rw [single_eq u I a,single_eq u I (τ a)]
  simp only [mon,powProduct,map_mul,map_prod,map_pow,extend_constant,extend_torus,extend_affine]
  simp only [flatten,eval₂Hom_C,eval₂Hom_X',flattenT,eval_constant,eval_torus]

theorem coefficient_retraction :
    ∃ t : ℂ →+ E, t 1 = 1 ∧ ∀ x y, t (τ x * y) = x * t y := by
  let _ := τ.toAlgebra
  obtain ⟨T,hT⟩ := (Algebra.linearMap E ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr τ.injective)
  refine ⟨T.toAddMonoidHom,?_,?_⟩
  · have e := DFunLike.congr_fun hT 1
    change T (τ 1) = 1 at e
    rw [map_one] at e
    exact e
  · intro x y
    exact T.map_smul x y

theorem reflect_unit {x : RingOf E s l} (h : IsUnit (extend τ s l x)) : IsUnit x := by
  obtain ⟨t,ht,ht'⟩ := coefficient_retraction τ
  let T := onCoeffs (Exponent s l) t
  have hT (a : RingOf E s l) (b : RingOf ℂ s l) :
      T (flatten s l (extend τ s l a) * b) = a * T b := by
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a c ha hc => rw [map_add,map_add,add_mul,map_add,ha,hc,add_mul]
    | single i x =>
      rw [flatten_extend]
      induction b using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add b c hb hc => rw [mul_add,map_add,hb,hc,map_add,mul_add]
      | single j y =>
        rw [single_mul_single,onCoeffs_single,onCoeffs_single,ht',single_mul_single]
  have e : T 1 = 1 := by
    rw [AddMonoidAlgebra.one_def,onCoeffs_single,ht,AddMonoidAlgebra.one_def]
  obtain ⟨b,hb⟩ := (h.map (flatten s l)).dvd (a := 1)
  exact isUnit_of_dvd_one ⟨T b,e.symm.trans ((congrArg T hb).trans (hT x b))⟩

theorem descend {x : RingOf E s l} (h : Squarefree (extend τ s l x)) : Squarefree x := by
  intro y hy
  apply reflect_unit τ
  apply h
  simpa only [map_mul] using map_dvd (extend τ s l) hy

end RPH.SimplePrime
