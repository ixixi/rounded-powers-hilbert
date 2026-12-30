module

public import RPH.Kronecker
public import RPH.Mignotte

@[expose] public section


/-! Specialization through a monic irreducible divisor and a degree-uniform
bound for its projective coefficient height. -/
noncomputable section
open Polynomial Height
open scoped Classical
namespace RPH.Factor
variable {k D : ℕ} {F G : Family k ℚ} {z : Fin k → ℤ} {y : ℚ}

theorem encoded_tuple (hm : F.Monic) (hd : totalDegree F ≤ D) (i : ↥(coeffIndex F)) :
    ∃ j : Fin ((D+1)^k * D + 1), (encode D k F).coeff j.val = coeffTuple F i := by
  let m := Finsupp.cons i.val.1 i.val.2
  have he : (flat F).coeff m = coeffTuple F i := by simp [m,flat_coeff,coeffTuple]
  have hn : (flat F).coeff m ≠ 0 := by
    rw [he]
    exact MvPolynomial.mem_support_iff.mp (Finset.mem_sigma.mp i.property).2
  have h := key_coeff hd (MvPolynomial.mem_support_iff.mpr hn)
  have hl := le_natDegree_of_ne_zero (h.symm ▸ hn : (encode D k F).coeff (key D m) ≠ 0)
  exact ⟨⟨_,Nat.lt_succ_of_le (hl.trans (encode_monic hm hd).2)⟩,h.trans he⟩

theorem monic_height (k D : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ F G : Family k ℚ, F.Monic → G.Monic → G ∣ F →
      totalDegree F ≤ D → polyHeight G ≤ A * (polyHeight F + 1) := by
  let N := (D+1)^k * D
  obtain ⟨A,hA,h⟩ := factor_height N
  refine ⟨(N+1 : ℝ)*A,one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_left (by positivity)) hA,?_⟩
  intro F G hf hg hd he
  have hG := (dvd_degree hf.ne_zero hd).trans he
  obtain ⟨hm,hn⟩ := encode_monic hf he
  have hc := h _ _ _ hm (encode_monic hg hG).1 (_root_.map_dvd (encode D k) hd) hn
    (polyHeight_nonneg F) (encode_height hf he)
  choose j hj using encoded_tuple hg hG
  let v (i : Fin (N+1)) := (encode D k G).coeff i.val
  have eq : v ∘ j = coeffTuple G := funext hj
  rw [polyHeight,Module.finrank_self,Nat.cast_one,div_one,← eq]
  refine (logHeight_comp_le j v).trans ((Bounds.tuple_bound v).trans ?_)
  calc
    _ ≤ ∑ _ : Fin (N+1), A * (polyHeight F + 1) := Finset.sum_le_sum fun i _ => hc i.val
    _ = _ := by simp [mul_assoc]

theorem irreducible_at_root (hf : F.Monic) (hy : (specialize F z).IsRoot y) :
    ∃ G : Family k ℚ, G.Monic ∧ G ∣ F ∧ Irreducible (generic G) ∧
      (specialize G z).IsRoot y := by
  let φ := (evalRingHom y).comp
    (mapRingHom (MvPolynomial.eval (fun i => (z i : ℚ))))
  have aux (P : Family k ℚ) (hp : P ∣ F) (h : φ P = 0) :
      ∃ Q : Family k ℚ, Q ∣ F ∧ Irreducible Q ∧ φ Q = 0 := by
    induction P using WfDvdMonoid.induction_on_irreducible with
    | zero => exact (hf.ne_zero (zero_dvd_iff.mp hp)).elim
    | unit u hu => exact ((hu.map φ).ne_zero h).elim
    | mul a i _ hi ih =>
      rw [map_mul,mul_eq_zero] at h
      rcases h with hi'|ha
      · exact ⟨i,(dvd_mul_right _ _).trans hp,hi,hi'⟩
      exact ih ((dvd_mul_left _ _).trans hp) ha
  obtain ⟨Q,hQ,hi,hq⟩ := aux F dvd_rfl hy
  obtain ⟨R,e⟩ := hQ
  have ht : Q.leadingCoeff * R.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul,← e,hf.leadingCoeff]
  have hu : IsUnit (C R.leadingCoeff) := isUnit_C.mpr
    (isUnit_iff_dvd_one.mpr ⟨_,(mul_comm _ _).trans ht |>.symm⟩)
  have hm : (Q * C R.leadingCoeff).Monic := by
    rw [Monic.def,leadingCoeff_mul,leadingCoeff_C,ht]
  refine ⟨_,hm,?_,hm.irreducible_iff_irreducible_map_fraction_map.mp
    ((irreducible_mul_isUnit hu).mpr hi),?_⟩
  · rw [e]
    exact mul_dvd_mul_left _ hu.dvd
  change φ _ = 0
  rw [map_mul,hq,zero_mul]

theorem eligible (hg : G.Monic) (hd : G ∣ F) (hn : ∀ y, ¬ (generic F).IsRoot y)
    (hy : (specialize G z).IsRoot y) : 2 ≤ G.natDegree := by
  have hp := Conjugate.positive hg hy
  by_contra e
  have he := hg.eq_X_add_C (by omega)
  have h : (generic G).IsRoot (-(algebraMap _ _ (G.coeff 0))) := by
    rw [generic,he]
    simp [IsRoot]
  exact hn _ (h.dvd (Polynomial.map_dvd _ hd))

end RPH.Factor
