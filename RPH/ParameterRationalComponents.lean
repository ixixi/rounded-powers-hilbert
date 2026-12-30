module

public import RPH.RootParameters

@[expose] public section


/-! Rational rows and the rational coefficient components of a
polynomial over the number field. Genericity transfers without taking
a new subsequence. -/
noncomputable section
open Filter Module MvPolynomial RPH.Parameters
open scoped Classical
namespace RPH.ParameterRational

variable {K I ι : Type} [Field K] [CharZero K]

def rows (K : Type) [Field K] [CharZero K] (x : ℕ → ι → ℚ) (n : ℕ) : ι → K :=
  algebraMap ℚ K ∘ x n

def component (b : Basis I ℚ K) (i : I) (P : MvPolynomial ι K) : MvPolynomial ι ℚ :=
  ∑ d ∈ P.support, monomial d (b.coord i (P.coeff d))

theorem component_eval (b : Basis I ℚ K) (i : I) (P : MvPolynomial ι K) (x : ι → ℚ) :
    eval x (component b i P) = b.coord i (eval (algebraMap ℚ K ∘ x) P) := by
  conv_rhs => rw [P.as_sum]
  rw [component,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [eval_monomial,eval_monomial]
  let r := d.prod (fun j e => x j ^ e)
  have he : d.prod (fun j e => (algebraMap ℚ K ∘ x) j ^ e) = algebraMap ℚ K r := by
    simp only [r,Finsupp.prod,Function.comp_apply,map_prod,map_pow]
  rw [he,mul_comm (P.coeff d),← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

theorem zero_iff (b : Basis I ℚ K) (P : MvPolynomial ι K) (x : ι → ℚ) :
    eval (algebraMap ℚ K ∘ x) P = 0 ↔ ∀ i, eval x (component b i P) = 0 := by
  rw [b.ext_elem_iff]
  simp only [component_eval,Basis.coord_apply,map_zero,Finsupp.coe_zero,Pi.zero_apply]

theorem equations_iff (b : Basis I ℚ K) (x : ℕ → ι → ℚ) (P : MvPolynomial ι K) :
    P ∈ equations (rows K x) ↔ ∀ i, component b i P ∈ equations x := by
  simp only [vanishes,rows,zero_iff b]
  exact forall_comm

theorem generic (K : Type) [Field K] [CharZero K] (x : ℕ → ι → ℚ) (h : Generic x) :
    Generic (rows K x) := by
  let b := Module.Free.chooseBasis ℚ K
  intro P hP
  obtain ⟨i,hi⟩ := not_forall.mp (mt (equations_iff b x P).mpr hP)
  exact (h _ hi).mono fun n hn he => hn ((zero_iff b _ _).mp he i)

theorem unchanged {F : Type} [Field F] (x : ℕ → ι → F) (h : Generic x)
    {r : ℕ → ℕ} (hr : StrictMono r) :
    equations (x ∘ r) = equations x ∧ Generic (x ∘ r) := by
  have he : equations (x ∘ r) = equations x := by
    apply le_antisymm
    · intro P hp
      by_contra hn
      obtain ⟨n,hne⟩ := (hr.tendsto_atTop.eventually (h P hn)).exists
      exact hne ((vanishes _).mp hp n)
    exact fun P hp => (vanishes _).mpr fun n => (vanishes _).mp hp (r n)
  exact ⟨he,fun P hp => hr.tendsto_atTop.eventually (h P (he ▸ hp))⟩

theorem simultaneous (K : Type) [Field K] [CharZero K] (x : ℕ → ι → ℚ)
    (h : Generic x) {r : ℕ → ℕ} (hr : StrictMono r) :
    (equations (x ∘ r) = equations x ∧ Generic (x ∘ r)) ∧
    (equations (rows K x ∘ r) = equations (rows K x) ∧ Generic (rows K x ∘ r)) :=
  ⟨unchanged x h hr,unchanged _ (generic K x h) hr⟩

theorem minimal (K : Type) [Field K] [CharZero K] [Finite ι] (x : ℕ → ι → ℚ) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ Generic (x ∘ r) ∧ Generic (rows K x ∘ r) ∧
      ∀ t : ℕ → ℕ, StrictMono t →
        equations ((rows K x ∘ r) ∘ t) = equations (rows K x ∘ r) ∧
        Generic ((rows K x ∘ r) ∘ t) := by
  obtain ⟨r,hr,h⟩ := minimal_closure x
  exact ⟨r,hr,h,generic K _ h,fun _ ht => (simultaneous K _ h ht).2⟩

end RPH.ParameterRational
