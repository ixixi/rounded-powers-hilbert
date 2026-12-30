module

public import RPH.KummerMinor

@[expose] public section


/-! The divisor test separates constant relations from finitely many
individual principal-divisor questions. -/
noncomputable section
open scoped Classical
open Matrix Multiplicative
namespace RPH.Kummer
variable {s : ℕ} {ι : Type} {L : Type} [Field L]
  (t : Lattice s →* Lˣ) (D : Lˣ →* Multiplicative (ι → ℤ))

def matrix : Matrix ι (Fin s) ℤ :=
  Matrix.of fun i j => (D (t (ofAdd (Pi.single j 1)))).toAdd i

theorem order_eq (u : Fin s → ℤ) :
    D (t (ofAdd u)) = ofAdd (matrix t D *ᵥ u) := by
  have hu : ∑ j, u j • (Pi.single j 1 : Fin s → ℤ) = u := by
    simp_rw [← Pi.single_smul',zsmul_eq_mul,mul_one]
    funext i
    rw [Finset.sum_apply]
    exact Fintype.sum_pi_single i u
  conv => lhs; rw [← hu,ofAdd_sum,map_prod,map_prod]
  apply Multiplicative.toAdd.injective
  rw [toAdd_prod,toAdd_ofAdd]
  funext i
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [ofAdd_zsmul,map_zpow,map_zpow,toAdd_zpow,Pi.smul_apply,zsmul_eq_mul,mul_comm]
  rfl

def projected (f : Fin s → ι) : Lˣ →* Lattice s where
  toFun x := ofAdd ((D x).toAdd ∘ f)
  map_one' := by rw [map_one]; rfl
  map_mul' a b := by rw [map_mul]; rfl

theorem projected_eq (f : Fin s → ι) (u : Fin s → ℤ) :
    projected D f (t (ofAdd u)) = ofAdd ((matrix t D).submatrix f id *ᵥ u) := by
  change ofAdd ((D (t (ofAdd u))).toAdd ∘ f) = _
  rw [order_eq]
  rfl

def constantKernel (C : Type) [Field C] [Algebra C L] : Prop :=
  ∀ x : Lˣ, D x = 1 → ∃ c : C, algebraMap C L c = x

def principalQuotient (x : Lˣ) (n : ℕ) : Prop :=
  ∃ d : ι → ℤ, (D x).toAdd = n • d ∧ ∃ y : Lˣ, (D y).toAdd = d

variable (C : Type) [Field C] [IsAlgClosed C] [Algebra C L]

theorem power_of_constant (x : Lˣ) {n : ℕ} (hn : 0 < n) (hc : ∃ c : C, algebraMap C L c = x) :
    ∃ y : Lˣ, x = y ^ n := by
  obtain ⟨c,hc⟩ := hc
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq c hn
  have he : (algebraMap C L a)^n = x := by rw [← map_pow,ha,hc]
  have h0 : algebraMap C L a ≠ 0 := fun h => x.ne_zero (by rw [← he,h,zero_pow hn.ne'])
  exact ⟨Units.mk0 _ h0, Units.ext (by rw [Units.val_pow_eq_pow_val];exact he.symm)⟩

theorem power_iff (hd : constantKernel D C) (x : Lˣ) {n : ℕ} (hn : 0 < n) :
    (∃ y : Lˣ, x = y ^ n) ↔ principalQuotient D x n := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨(D y).toAdd, by rw [map_pow,toAdd_pow],y,rfl⟩
  rintro ⟨_,he,y,rfl⟩
  have h1 : D (x / y^n) = 1 := by
    rw [map_div,map_pow,div_eq_one]
    exact Multiplicative.toAdd.injective (by rw [toAdd_pow,he])
  obtain ⟨z,hz⟩ := power_of_constant C _ hn (hd _ h1)
  exact ⟨z*y, by rw [mul_pow,← hz,div_mul_cancel]⟩

def residue {n : ℕ} (u : Fin s → Fin n) : Fin s → ℤ := fun i => (u i).val

def test (n : ℕ) : Prop :=
  ∀ u : Fin s → Fin n, (∃ i, (u i).val ≠ 0) →
    ¬ principalQuotient D (t (ofAdd (residue u))) n

theorem test_iff (hd : constantKernel D C) {n : ℕ} (hn : 0 < n) :
    test t D n ↔ KummerTest t n := by
  constructor
  · intro h u y hy
    have hn' : 0 < (n : ℤ) := by omega
    let v := fun i => u i / n
    let a : Fin s → Fin n := fun i => ⟨(u i % n).toNat,by
      have := Int.emod_lt_of_pos (u i) hn'
      omega⟩
    have e : u = residue a + n • v := by
      funext i
      simp only [residue,a,v,Pi.add_apply,nsmul_eq_mul,
        Int.toNat_of_nonneg (Int.emod_nonneg _ hn'.ne')]
      exact (Int.emod_add_mul_ediv _ _).symm
    rw [e,ofAdd_add,ofAdd_nsmul,map_mul,map_pow] at hy
    have he : t (ofAdd (residue a)) = (y / t (ofAdd v)) ^ n := by
      rw [div_pow,← hy,mul_div_cancel_right]
    have hz : ∀ i, (a i).val = 0 := fun i => by_contra fun he' =>
      h a ⟨i,he'⟩ ((power_iff D C hd _ hn).mp ⟨_,he⟩)
    exact ⟨v, e.trans (by rw [show residue a = 0 from funext fun i => by simp [residue,hz],
      zero_add])⟩
  intro h u hi hu
  obtain ⟨y,hy⟩ := (power_iff D C hd _ hn).mpr hu
  obtain ⟨v,hv⟩ := h _ y hy
  obtain ⟨i,hi⟩ := hi
  have hdv : (n : ℤ) ∣ (u i).val := ⟨v i,by simpa [residue,nsmul_eq_mul] using congrFun hv i⟩
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdv (by omega)
  omega

variable [CharZero C] [CharZero L]

theorem alternatives (hd : constantKernel D C) :
    (∃ u : Fin s → ℤ, u ≠ 0 ∧ (∀ n : ℕ, 1 < n → ¬ ∃ v, u = n • v) ∧
      (∃ c : C, algebraMap C L c = t (ofAdd u)) ∧ ∀ n : ℕ, 1 < n → ¬ maximal t n) ∨
    (∃ f : Fin s → ι, ((matrix t D).submatrix f id).det ≠ 0 ∧
      ((∀ n : ℕ, 0 < n → maximal t n) ↔
        ∀ p ∈ ((matrix t D).submatrix f id).det.natAbs.primeFactors, test t D p)) := by
  by_cases h : ∀ u, matrix t D *ᵥ u = 0 → u = 0
  · obtain ⟨f,hf⟩ := select_rows _ h
    right
    refine ⟨f,hf,?_⟩
    rw [finite C t (projected D f) _ hf (projected_eq t D f)]
    exact forall_congr' fun p => forall_congr' fun hp =>
      (test_iff t D C hd (Nat.mem_primeFactors.mp hp).1.pos).symm
  push Not at h
  obtain ⟨u,hu,hv,h0⟩ := primitive_relation (matrix t D) (by
    obtain ⟨u,hu,hv⟩ := h
    exact ⟨u,hv,hu⟩)
  have hc := hd (t (ofAdd u)) (by rw [order_eq,hv,ofAdd_zero])
  left
  refine ⟨u,hu,h0,hc,?_⟩
  intro n hn hm
  obtain ⟨y,hy⟩ := power_of_constant C _ (by omega : 0 < n) hc
  exact h0 n hn ((maximal_iff C t (by omega : 0 < n)).mp hm _ _ hy)

end RPH.Kummer
