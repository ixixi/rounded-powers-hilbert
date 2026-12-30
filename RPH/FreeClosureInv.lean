module

public import RPH.FreeClosureSpec

@[expose] public section


/-! Fixed loci of the generating reflections of the power map. -/
noncomputable section
open scoped Classical
open MvPolynomial
namespace RPH.FreeClosure
open Coordinate Newton StandardSums

variable {s d N : ℕ}

/-- The first d elementary symmetric polynomials. -/
def elem (s d : ℕ) (k : Fin d) : Params s ℂ := esymm (Fin s) ℂ (k.val+1)

theorem elem_indep (hd : d ≤ s) : AlgebraicIndependent ℂ (elem s d) := by
  intro p q he
  apply esymmAlgHom_injective ℂ (hd.trans (Fintype.card_fin _).ge)
  apply Subtype.ext
  rw [esymmAlgHom_apply,esymmAlgHom_apply]
  exact he

theorem elem_map (s d N : ℕ) :
    (algebraMap (Params s ℂ) (F s)) ∘ expand N ∘ elem s d =
      first d (E (free s N)) := by
  have h : (aeval (R := ℂ) (@coord s)).toRingHom = algebraMap (Params s ℂ) (F s) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change aeval (@coord s) (C c) = pol (C c)
      rw [aeval_C]
      rfl
    · intro i
      exact aeval_X _ _
  funext i
  rw [Function.comp_apply,Function.comp_apply,← h,AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom,aeval_expand]
  rfl

theorem swap_fixed (hd : d ≤ s) (i j : Fin (s+1)) (hij : i ≠ j)
    (p : Params (s+1) ℂ) (hp : Over (elem (s+1) d) p) :
    rename (Equiv.swap i j) p = p := by
  obtain ⟨v,hv,h⟩ := diagonal_independent hd i j hij
  apply fixed hp _ _ (aeval v) h
  · apply algHom_ext
    intro k
    by_cases hi : k = i
    · subst k
      simp [hv]
    by_cases hj : k = j
    · subst k
      simp [hv]
    simp [Equiv.swap_apply_of_ne_of_ne hi hj]
  · funext k
    exact rename_esymm _ _ _ (Equiv.swap i j)

theorem symmetric (hd : d < s) (p : Params s ℂ) (hp : Over (elem s d) p) :
    IsSymmetric p := by
  cases s with
  | zero => omega
  | succ s =>
    intro π
    induction π using Equiv.Perm.swap_induction_on with
    | one => simp
    | swap_mul π i j hij ih =>
      change rename (Equiv.swap i j ∘ π) p = p
      rw [← rename_rename,ih]
      exact swap_fixed (by omega) i j hij p hp

def scale (c : Fin s → ℂ) : Params s ℂ →ₐ[ℂ] Params s ℂ :=
  aeval (fun j => C (c j) * X j)

theorem scale_coeff (c : Fin s → ℂ) (p : Params s ℂ) (m : Fin s →₀ ℕ) :
    (scale c p).coeff m = p.coeff m * ∏ j, c j ^ m j := by
  induction p using induction_on' with
  | add p q hp hq => simp [hp,hq,add_mul]
  | monomial n a =>
    have h : scale c (monomial n a) = monomial n (a * ∏ j, c j ^ n j) := by
      rw [scale,aeval_monomial,monomial_eq,algebraMap_eq,Finsupp.prod_pow,Finsupp.prod_pow]
      simp only [mul_pow,Finset.prod_mul_distrib,map_mul,map_prod,map_pow,mul_assoc]
    rw [h,coeff_monomial,coeff_monomial]
    split
    · subst n
      rfl
    · simp

theorem scale_fixed (hd : d ≤ s) (hn : 0 < N) (i : Fin (s+1)) (ζ : ℂ)
    (hζ : ζ ^ N = 1) (p : Params (s+1) ℂ) (hp : Over (expand N ∘ elem (s+1) d) p) :
    scale (fun j => if j = i then ζ else 1) p = p := by
  obtain ⟨v,hv,h⟩ := zero_independent hd hn i
  let c := fun j => if j = i then ζ else (1 : ℂ)
  have he : (scale c).comp (expand N) = expand N := by
    apply algHom_ext
    intro k
    rw [AlgHom.comp_apply,expand_X,map_pow,scale,aeval_X,mul_pow,← map_pow]
    by_cases hk : k = i <;> simp [c,hk,hζ]
  apply fixed hp (scale c) _ (aeval v)
  · have eq : (aeval (R := ℂ) v) ∘ expand N ∘ elem (s+1) d = first d (E (v ^ N)) := by
      funext k
      rw [Function.comp_apply,Function.comp_apply,aeval_expand]
      rfl
    rwa [eq]
  · apply algHom_ext
    intro k
    by_cases hk : k = i <;> simp [scale,c,hk,hv]
  · funext k
    exact DFunLike.congr_fun he _

theorem divisibility (hd : d < s) (hn : 0 < N) (p : Params s ℂ)
    (hp : Over (expand N ∘ elem s d) p) (m : Fin s →₀ ℕ) (hm : m ∈ p.support)
    (i : Fin s) : N ∣ m i := by
  cases s with
  | zero => omega
  | succ s =>
    let ζ := Complex.exp (2 * Real.pi * Complex.I / N)
    have hζ : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hn.ne'
    apply hζ.dvd_of_pow_eq_one
    have he := scale_coeff (fun j => if j = i then ζ else 1) p m
    rw [scale_fixed (by omega) hn i ζ hζ.pow_eq_one p hp] at he
    simp only [ite_pow,one_pow,Fintype.prod_ite_eq'] at he
    exact mul_left_cancel₀ (mem_support_iff.mp hm) (he.symm.trans (mul_one _).symm)

theorem power_descent (hd : d < s) (hn : 0 < N) (p : Params s ℂ)
    (hp : Over (expand N ∘ elem s d) p) :
    ∃ q : Params s ℂ, expand N q = p ∧ Over (elem s d) q := by
  have h : p ∈ (expand N (σ := Fin s) (R := ℂ)).range := by
    rw [p.as_sum]
    apply Subalgebra.sum_mem
    intro m hm
    choose f hf using divisibility hd hn p hp m hm
    let a : Fin s →₀ ℕ := Finsupp.equivFunOnFinite.symm f
    have he : N • a = m := by
      ext j
      simp [a,hf j]
    exact ⟨monomial a (p.coeff m),by simp [he]⟩
  obtain ⟨q,rfl⟩ := h
  exact ⟨q,rfl,over_of_map _ (expand_injective hn) hp⟩

end RPH.FreeClosure
