module

public import RPH.LocalPermutationChart

@[expose] public section


/-! Removing the unique double point leaves exactly d-2 simple roots. -/
noncomputable section
open Polynomial
namespace RPH.LocalPermutation

variable {F P p q : ℂ[X]} {a b : ℂ} {d : ℕ}

structure Double (F : ℂ[X]) (a : ℂ) : Prop where
  root : F.eval a = 0
  first : F.derivative.eval a = 0
  second : F.derivative.derivative.eval a ≠ 0
  unique : ∀ z, F.eval z = 0 → F.derivative.eval z = 0 → z = a

theorem Double.remove (h : Double F a) : ∃ P : ℂ[X],
    F = (X - C a)^2 * P ∧ P.eval a ≠ 0 ∧ P.Separable ∧ P.natDegree + 2 = F.natDegree := by
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr (show F.IsRoot a from h.root)
  have he := h.first
  rw [hQ] at he
  have hq : Q.IsRoot a := by simpa [Polynomial.IsRoot.def,derivative_mul] using he
  obtain ⟨P,hP⟩ := dvd_iff_isRoot.mpr hq
  have hf : F = (X - C a)^2 * P := by rw [hQ,hP,sq,mul_assoc]
  have hp : P.eval a ≠ 0 := by
    intro hz
    apply h.second
    rw [hQ,hP]
    simp [derivative_mul,hz]
  refine ⟨P,hf,hp,?_,?_⟩
  · rw [Separable, isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
    intro z
    by_cases hz : P.eval z = 0
    · right
      change P.derivative.eval z ≠ 0
      intro hd
      have hza := h.unique z (by rw [hf]; simp [hz]) (by rw [hQ,hP]; simp [derivative_mul,hz,hd])
      exact hp (hza ▸ hz)
    · exact .inl hz
  · have hn : P ≠ 0 := by rintro rfl; exact hp eval_zero
    rw [hf,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero a)) hn,natDegree_pow,
      natDegree_X_sub_C]
    omega

theorem simple_roots (hF : F.Separable) :
    Fintype.card (F.rootSet ℂ) = F.natDegree ∧
    ∀ x : F.rootSet ℂ, F.eval x.val = 0 ∧ F.derivative.eval x.val ≠ 0 := by
  refine ⟨card_rootSet_eq_natDegree hF (IsAlgClosed.splits _),?_⟩
  intro x
  have hz : F.eval x.val = 0 := (mem_rootSet_of_ne hF.ne_zero).mp x.property
  rw [Separable, isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ] at hF
  exact ⟨hz, (hF x).resolve_left (not_not.mpr hz)⟩

theorem Double.charts (h : Double (p - C b * q) a)
    (hq : ∀ x : ℂ, (p - C b * q).eval x = 0 → q.eval x ≠ 0) :
    ∃ P : ℂ[X], P.natDegree + 2 = (p - C b * q).natDegree ∧ P.Separable ∧
    Nonempty (Chart p q b a 2) ∧ ∀ x : P.rootSet ℂ, x.val ≠ a ∧
      (p - C b * q).eval x.val = 0 ∧ Nonempty (Chart p q b x 1) := by
  obtain ⟨P,hP,hpa,hsep,hdeg⟩ := h.remove
  refine ⟨P,hdeg,hsep,double_chart (hq a h.root) hP hpa,?_⟩
  intro x
  have hz := ((simple_roots hsep).2 x).1
  have hne : x.val ≠ a := fun he => hpa (he ▸ hz)
  have hr : (p - C b * q).eval x.val = 0 := by rw [hP]; simp [hz]
  exact ⟨hne,hr,simple_chart (hq _ hr) hr (fun he => hne (h.unique x hr he))⟩

end RPH.LocalPermutation
