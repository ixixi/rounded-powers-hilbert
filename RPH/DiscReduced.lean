module

public import RPH.DiscPolynomial

@[expose] public section


/-! Irreducibility of the monic discriminant over every characteristic-zero
field. A nonconstant symmetric divisor of the squared Vandermonde vanishes
on all diagonals. Its quotient by one root difference is antisymmetric
in that pair and therefore vanishes on the same diagonal. -/

noncomputable section
open MvPolynomial Finset
open scoped Classical
namespace RPH.Disc
variable {d : ℕ} {K : Type} [Field K]
local notation "A" => MvPolynomial (Fin d) K

theorem linear_irreducible {i j : Fin d} (h : i < j) : Irreducible (X j - X i : A) := by
  have hn : (X j - X i : A) ≠ 0 := sub_ne_zero.mpr (X_injective.ne h.ne')
  refine ⟨fun hu => ?_,fun a b he => ?_⟩
  · have h0 := (MvPolynomial.isUnit_iff.mp hu).1
    simp [coeff_zero_X] at h0
  have hl := totalDegree_sub (X j : A) (X i)
  rw [he,totalDegree_mul_of_isDomain (left_ne_zero_of_mul (he ▸ hn))
    (right_ne_zero_of_mul (he ▸ hn)),totalDegree_X,totalDegree_X] at hl
  have aux {p : A} (hp : p ≠ 0) (hp' : p.totalDegree = 0) : IsUnit p := by
    rw [totalDegree_eq_zero_iff_eq_C] at hp'
    rw [hp'] at hp ⊢
    exact IsUnit.map C (isUnit_iff_ne_zero.mpr fun h0 => hp (by rw [h0,map_zero]))
  rcases show a.totalDegree = 0 ∨ b.totalDegree = 0 by omega with h|h
  · exact .inl (aux (left_ne_zero_of_mul (he ▸ hn)) h)
  · exact .inr (aux (right_ne_zero_of_mul (he ▸ hn)) h)

theorem diagonal_dvd {p : A} (hs : p.IsSymmetric) (hu : ¬IsUnit p)
    (hp : p ∣ vand (X : Fin d → A)^2) {i j : Fin d} (h : i < j) : X j - X i ∣ p := by
  have hv : vand (X : Fin d → A) ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr X_injective
  obtain ⟨q,hq,hqp⟩ := WfDvdMonoid.exists_irreducible_factor hu
    (ne_zero_of_dvd_ne_zero (pow_ne_zero 2 hv) hp)
  have hh := hq.prime.dvd_of_dvd_pow (hqp.trans hp)
  rw [vand_prod] at hh
  obtain ⟨a,_,ha⟩ := (hq.prime.dvd_finsetProd_iff _).mp hh
  obtain ⟨b,hb,hbq⟩ := (hq.prime.dvd_finsetProd_iff _).mp ha
  have hab := mem_Ioi.mp hb
  have hbp := (hq.dvd_symm (linear_irreducible hab) hbq).trans hqp
  let τ := Equiv.swap a i
  let σ := (Equiv.swap (τ b) j) * τ
  have ht : τ a = i := Equiv.swap_apply_left _ _
  have hbi : τ b ≠ i := ht ▸ τ.injective.ne hab.ne'
  have hsa : σ a = i := by
    change Equiv.swap (τ b) j (τ a) = _
    rw [ht,Equiv.swap_apply_of_ne_of_ne hbi.symm h.ne]
  have hsb : σ b = j := Equiv.swap_apply_left _ _
  have e := map_dvd (rename σ) hbp
  rwa [hs σ,map_sub,rename_X,rename_X,hsa,hsb] at e

theorem vand_simple {i j : Fin d} (h : i < j) :
    ∃ (r : A) (φ : Fin d → Fin d), vand (X : Fin d → A) = (X j - X i) * r ∧
      φ i = φ j ∧ rename φ r ≠ 0 := by
  let φ : Fin d → Fin d := fun k => if k = j then i else k
  let v (k l : Fin d) : A := X l - X k
  let u (k : Fin d) := ∏ l ∈ Ioi k, v k l
  refine ⟨(∏ l ∈ (Ioi i).erase j, v i l) * ∏ k ∈ univ.erase i, u k,φ,?_,by simp [φ],?_⟩
  · rw [vand_prod,← mul_assoc]
    change _ = v i j * _ * _
    rw [mul_prod_erase _ _ (mem_Ioi.mpr h)]
    exact (mul_prod_erase _ u (mem_univ i)).symm
  have aux (k l : Fin d) (hkl : k < l) (hn : k ≠ i ∨ l ≠ j) : rename φ (v k l) ≠ 0 := by
    rw [show v k l = X l - X k by rfl,map_sub,rename_X,rename_X]
    apply sub_ne_zero.mpr
    apply X_injective.ne
    unfold φ
    split_ifs <;> omega
  rw [map_mul,map_prod,map_prod]
  refine mul_ne_zero (prod_ne_zero_iff.mpr fun l hl => ?_) (prod_ne_zero_iff.mpr fun k hk => ?_)
  · exact aux i l (mem_Ioi.mp (mem_erase.mp hl).2) (.inr (mem_erase.mp hl).1)
  · unfold u
    rw [map_prod]
    exact prod_ne_zero_iff.mpr fun l hl => aux k l (mem_Ioi.mp hl) (.inl (mem_erase.mp hk).1)

theorem quotient_vanishes [CharZero K] {i j : Fin d} (h : i < j) {p : A}
    (hs : ((X j - X i) * p).IsSymmetric) {φ : Fin d → Fin d} (he : φ i = φ j) :
    rename φ p = 0 := by
  have hx := hs (Equiv.swap i j)
  rw [map_mul,map_sub,rename_X,rename_X,Equiv.swap_apply_left,Equiv.swap_apply_right,
    ← neg_sub (X j) (X i),neg_mul,← mul_neg] at hx
  have hne := sub_ne_zero.mpr (X_injective.ne h.ne' : (X j : A) ≠ X i)
  have hh := congrArg (rename φ) (mul_left_cancel₀ hne hx)
  have hf : φ ∘ (Equiv.swap i j) = φ := by
    funext k
    by_cases hi : k = i
    · simp [hi,he]
    by_cases hj : k = j
    · simp [hj,he]
    simp [Equiv.swap_apply_of_ne_of_ne hi hj]
  rw [map_neg,rename_rename,hf] at hh
  exact neg_eq_self.mp hh

theorem unit_of_elem_unit {p : A}
    (hu : IsUnit (bind₁ (fun i : Fin d => esymm (Fin d) K (i.val+1)) p)) : IsUnit p := by
  obtain ⟨c,hc,he⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  have hh : p = C c := by
    apply esymmAlgHom_injective K (Fintype.card_fin d).ge
    apply Subtype.ext
    rw [esymmAlgHom_apply,esymmAlgHom_apply,aeval_C,aeval_eq_bind₁,he]
    rfl
  rw [hh]
  exact hc.map C

theorem geometric [CharZero K] (hd : 2 ≤ d) :
    Irreducible (map (algebraMap ℤ K) (poly d)) := by
  let f := bind₁ (fun i : Fin d => esymm (Fin d) K (i.val+1))
  have hv := poly_map (algebraMap ℤ K) d
  change f _ = _ at hv
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  have hij : i < j := by exact Nat.zero_lt_succ _
  obtain ⟨r,φ,hr,he,hne⟩ := vand_simple (K := K) hij
  have hs (p : A) : (f p).IsSymmetric := by
    have ha := (esymmAlgHom (Fin d) K d p).property
    rw [esymmAlgHom_apply,aeval_eq_bind₁] at ha
    exact ha
  refine ⟨fun hu => ?_,fun a b hab => ?_⟩
  · have hx := hu.map f
    rw [hv,hr] at hx
    exact (linear_irreducible hij).not_isUnit (isUnit_of_dvd_unit
      ((dvd_mul_right _ r).trans (dvd_pow_self _ (by decide : 2 ≠ 0))) hx)
  rw [hab,map_mul] at hv
  by_cases hua : IsUnit a
  · exact Or.inl hua
  right
  by_contra hub
  obtain ⟨s,es⟩ := diagonal_dvd (hs a) (fun h => hua (unit_of_elem_unit h))
    (hv ▸ dvd_mul_right _ (f b)) hij
  obtain ⟨t,et⟩ := diagonal_dvd (hs b) (fun h => hub (unit_of_elem_unit h))
    (hv ▸ dvd_mul_left _ (f a)) hij
  have van := quotient_vanishes hij (es ▸ hs a : ((X j - X i) * s).IsSymmetric) he
  rw [es,et,hr,mul_pow,mul_mul_mul_comm,← sq] at hv
  have hh := congrArg (rename φ) (mul_left_cancel₀ (pow_ne_zero 2
    (sub_ne_zero.mpr (X_injective.ne hij.ne'))) hv)
  rw [map_mul,van,zero_mul,map_pow] at hh
  exact pow_ne_zero 2 hne hh.symm

/-- A fixed affine shift of each nonconstant coefficient. -/
def shifted (c b : Fin d → ℤ) : MvPolynomial (Fin d) ℤ :=
  bind₁ (fun i => C (c i) * X i + C (b i)) (poly d)

theorem eval_shifted (c b z : Fin d → ℤ) :
    eval z (shifted c b) = disc (fun i => c i*z i + b i) := by
  simp only [disc,shifted,← aeval_eq_eval,aeval_bind₁,map_add,map_mul,aeval_X,aeval_C]
  rfl

theorem geometric_shift [CharZero K] (hd : 2 ≤ d) (c b : Fin d → ℤ) (hc : ∀ i, c i ≠ 0) :
    Irreducible (map (algebraMap ℤ K) (shifted c b)) := by
  let f := bind₁ (fun i : Fin d => C (c i : K) * X i + C (b i : K))
  let g := bind₁ (fun i : Fin d => C (c i : K)⁻¹ * (X i - C (b i : K)))
  have ne (i) : (c i : K) ≠ 0 := by exact_mod_cast hc i
  have gf : g.comp f = AlgHom.id K A := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply,f,g,bind₁_X_right,map_add,map_mul,bind₁_C_right,AlgHom.id_apply]
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ (ne i),map_one,one_mul,sub_add_cancel]
  have fg : f.comp g = AlgHom.id K A := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply,f,g,bind₁_X_right,map_sub,map_mul,bind₁_C_right,AlgHom.id_apply]
    rw [add_sub_cancel_right,← mul_assoc,← map_mul,inv_mul_cancel₀ (ne i),map_one,one_mul]
  let e := AlgEquiv.ofAlgHom f g fg gf
  simp only [shifted,map_bind₁,map_add,map_mul,map_C,map_X,algebraMap_int_eq]
  exact (MulEquiv.irreducible_iff e).mpr (geometric hd)

end RPH.Disc
