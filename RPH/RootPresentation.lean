module

public import RPH.ConstantEquations

@[expose] public section


/-! A fraction with a least-support denominator is canonical after choosing
one nonzero denominator coefficient to be one. Its presentation is fixed
under any change of constants fixing the rational function. -/
noncomputable section
open MvPolynomial RPH.Constants
open scoped Classical
namespace RPH.Presentation
variable {k : ℕ} {K L : Type} [Field K] [Field L]

theorem canonical (x : Functions k K) :
    ∃ p q : Params k K, q ≠ 0 ∧ x * pol q = pol p ∧
      ∀ σ : K →+* K, changeField k σ x = x →
        MvPolynomial.map σ p = p ∧ MvPolynomial.map σ q = q := by
  have hd : ∃ n : ℕ, ∃ p q : Params k K, q ≠ 0 ∧ x * pol q = pol p ∧ q.support.card = n := by
    obtain ⟨p,q,hq,h⟩ := IsFractionRing.div_surjective (Params k K) x
    exact ⟨_,p,q,nonZeroDivisors.ne_zero hq,((div_eq_iff
      (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := Functions k K) hq)).mp h).symm,rfl⟩
  obtain ⟨r,s,hs,hr,hmin⟩ := Nat.find_spec hd
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hs)
  have hc := mem_support_iff.mp hi
  let a := (s.coeff i)⁻¹
  let p := a • r
  let q := a • s
  have he : q.support = s.support := by
    ext m
    simp [mem_support_iff,q,a,hc]
  have hp : x * pol q = pol p := by
    rw [show q = C a * s from (smul_eq_C_mul _ _),
      show p = C a * r from (smul_eq_C_mul _ _),pol,pol,_root_.map_mul,
      _root_.map_mul,mul_left_comm,hr]
  have hqi : q.coeff i = 1 := by simp [q,a,hc]
  have hq : q ≠ 0 := by intro e; simp [e] at hqi
  refine ⟨p,q,hq,hp,?_⟩
  intro σ hσ
  have h := congrArg (changeField k σ) hp
  rw [_root_.map_mul,hσ,change_pol,change_pol] at h
  have hq' : MvPolynomial.map σ q = q := by
    by_contra ne
    let t := MvPolynomial.map σ q - q
    have ht : t.support ⊂ q.support := by
      constructor
      · intro j hj
        rw [mem_support_iff] at hj ⊢
        exact fun e => hj (by simp [t,coeff_map,e])
      · intro hsub
        exact mem_support_iff.mp (hsub (he.symm ▸ hi)) (by simp [t,coeff_map,hqi])
    have h' : x * pol t = pol (MvPolynomial.map σ p - p) := by
      rw [show t = MvPolynomial.map σ q - q from rfl,pol,pol,_root_.map_sub,_root_.map_sub,mul_sub,h,hp]
    have hl := Nat.find_min' hd (show ∃ u v : Params k K,
      v ≠ 0 ∧ x * pol v = pol u ∧ v.support.card = t.support.card from
      ⟨_,t,sub_ne_zero.mpr ne,h',rfl⟩)
    rw [← hmin,← he] at hl
    exact (not_lt.mpr hl) (Finset.card_lt_card ht)
  rw [hq',hp] at h
  exact ⟨(IsFractionRing.injective _ _) h.symm,hq'⟩

theorem unmap_fraction (ι : K →+* L) {x : Functions k L} {p q : Params k L}
    (hq : q ≠ 0) (h : x * pol q = pol p) (hp' : ∀ m, p.coeff m ∈ ι.range)
    (hq' : ∀ m, q.coeff m ∈ ι.range) :
    ∃ w, changeField k ι w = x := by
  obtain ⟨p,rfl⟩ := unmap ι p hp'
  obtain ⟨q,rfl⟩ := unmap ι q hq'
  refine ⟨pol p / pol q,?_⟩
  rw [map_div₀,change_pol,change_pol]
  exact (div_eq_iff (fun e => hq ((IsFractionRing.injective _ _)
    (e.trans (map_zero _).symm)))).mpr h.symm

end RPH.Presentation
