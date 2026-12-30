module

public import RPH.Regular

@[expose] public section


/-! Heights for fixed polynomial constructions over the integers.  The ordering of
the quantifiers keeps the constants independent of both the number field and the point. -/
noncomputable section
open Polynomial Height
open scoped Classical
namespace RPH.Bounds
variable {k D : ℕ} {K ι : Type} [Field K] [NumberField K]

theorem tuple_bound [Fintype ι] (x : ι → K) :
    logHeight x ≤ ∑ i, logHeight₁ (x i) := by
  let y (i : ι) := ![x i,1]
  have hn (i : ι) : y i ≠ 0 := by simp [y]
  let f (i j : ι) : Fin 2 := if i = j then 0 else 1
  have h : (fun a : ι → Fin 2 => ∏ i, y i (a i)) ∘ f = x := by
    funext i
    rw [Function.comp_apply,Finset.prod_eq_single i]
    · simp [f,y]
    · intro j _ hj
      simp [f,y,Ne.symm hj]
    · simp
  simp_rw [logHeight₁_eq_logHeight]
  rw [← logHeight_fun_prod_eq (ι := fun _ => Fin 2) (x := y) hn]
  exact h ▸ logHeight_comp_le f (fun a : ι → Fin 2 => ∏ i, y i (a i))

theorem normalized_bound {F : Family k K} (hf : F ≠ 0) (n : ℕ) (m : Fin k →₀ ℕ) :
    logHeight₁ (((normalized F).coeff n).coeff m) ≤ logHeight (coeffTuple F) := by
  rw [normalized,coeff_smul,MvPolynomial.coeff_smul,smul_eq_mul,mul_comm,← div_eq_mul_inv]
  by_cases h : (F.coeff n).coeff m = 0
  · rw [h,zero_div,logHeight₁_zero]
    exact logHeight_nonneg _
  have hmem (i : ℕ) (d : Fin k →₀ ℕ) (hp : (F.coeff i).coeff d ≠ 0) :
      Sigma.mk i d ∈ coeffIndex F := by
    rw [coeffIndex,Finset.mem_sigma,mem_support_iff,MvPolynomial.mem_support_iff]
    exact ⟨fun e => hp (by rw [e];simp),hp⟩
  let i : ↥(coeffIndex F) := ⟨_, hmem n m h⟩
  let j : ↥(coeffIndex F) :=
    ⟨_,hmem F.natDegree (pivotPosition F.leadingCoeff.support) (pivot_ne hf)⟩
  have he : coeffTuple F ∘ ![i,j] = ![(F.coeff n).coeff m,pivot F] := by
    funext a
    fin_cases a <;> rfl
  rw [logHeight₁_div_eq_logHeight, ← he]
  exact logHeight_comp_le _ _

abbrev ZPoly (ι : Type) := MvPolynomial ι ℤ

def ev (x : ι → K) : ZPoly ι →+* K := MvPolynomial.eval₂Hom (Int.castRingHom K) x

def Bound (p : ZPoly ι) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Type) [Field K] [NumberField K] (x : ι → K) (h : ℝ),
    0 ≤ h → (∀ i, logHeight₁ (x i) ≤ h) →
    logHeight₁ (ev x p) ≤ C * (h + Module.finrank ℚ K)

theorem bound_add {p q : ZPoly ι} (hp : Bound p) (hq : Bound q) : Bound (p+q) := by
  obtain ⟨A,hA,hp⟩ := hp
  obtain ⟨B,hB,hq⟩ := hq
  have ht := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  refine ⟨Real.log 2+A+B,by positivity,?_⟩
  intro K fld num x h hh hx
  rw [map_add]
  apply (logHeight₁_add_le ..).trans
  rw [NumberField.totalWeight_eq_finrank]
  linarith [hp K x h hh hx,hq K x h hh hx,mul_nonneg ht hh]

theorem bound_nat (a : ℕ) : Bound (ι := ι) (MvPolynomial.C (a : ℤ)) := by
  have h1 : Bound (ι := ι) (MvPolynomial.C 1) := by
    refine ⟨0, le_rfl, ?_⟩
    intro K fld num x h hh hx
    simp
  induction a with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    intro K fld num x h hh hx
    simp
  | succ n ih =>
    rw [Nat.cast_succ,map_add]
    exact bound_add ih h1

theorem bound_int (a : ℤ) : Bound (ι := ι) (MvPolynomial.C a) := by
  rcases Int.eq_nat_or_neg a with ⟨n,rfl|rfl⟩
  · exact bound_nat n
  obtain ⟨A,hA,hp⟩ := bound_nat (ι := ι) n
  refine ⟨A,hA,?_⟩
  intro K fld num x h hh hx
  rw [map_neg,map_neg,logHeight₁_neg]
  exact hp K x h hh hx

theorem bound (p : ZPoly ι) : Bound p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact bound_int _
  | add _ _ hp hq => exact bound_add hp hq
  | mul_X p i hp =>
    obtain ⟨A,hA,hp⟩ := hp
    refine ⟨A + 1,by positivity,?_⟩
    intro K fld num x h hh hx
    rw [map_mul,show ev x (MvPolynomial.X i) = x i from MvPolynomial.eval₂Hom_X' ..]
    apply (logHeight₁_mul_le ..).trans
    linarith [hp K x h hh hx,hx i,Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ K)]

abbrev Template (k : ℕ) (ι : Type) := Polynomial (MvPolynomial (Fin k) (ZPoly ι))

def applyAt (p : Template k ι) (x : ι → K) : Family k K :=
  p.map (MvPolynomial.map (ev x))

def deg (p : Template k ι) : ℕ :=
  p.support.sup fun n => n + (p.coeff n).totalDegree

def indices (p : Template k ι) :=
  p.support.sigma fun n => (p.coeff n).support

omit [NumberField K] in
theorem indices_subset (p : Template k ι) (x : ι → K) : coeffIndex (applyAt p x) ⊆ indices p := by
  intro i hi
  rw [coeffIndex,Finset.mem_sigma,applyAt,coeff_map] at hi
  rw [indices,Finset.mem_sigma]
  exact ⟨support_map_subset _ _ hi.1, MvPolynomial.support_map_subset _ _ hi.2⟩

omit [NumberField K] in
theorem degree_bound (p : Template k ι) (x : ι → K) : totalDegree (applyAt p x) ≤ deg p := by
  apply Finset.sup_le
  intro n hn
  apply le_trans _ (Finset.le_sup (f := fun i => i + (p.coeff i).totalDegree)
    (support_map_subset _ p hn))
  rw [applyAt,coeff_map]
  exact Nat.add_le_add_left (Finset.sup_mono (MvPolynomial.support_map_subset _ _)) _

theorem height_bound (p : Template k ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Type) [Field K] [NumberField K] (x : ι → K) (h : ℝ),
      0 ≤ h → (∀ i, logHeight₁ (x i) ≤ h) →
      polyHeight (applyAt p x) ≤ C * (h / Module.finrank ℚ K + 1) := by
  let c (i : ↥(indices p)) := (p.coeff i.val.1).coeff i.val.2
  choose A hA h using fun i => bound (c i)
  refine ⟨∑ i, A i, Finset.sum_nonneg (fun i _ => hA i), ?_⟩
  intro K fld num x v hv hx
  let f : ↥(coeffIndex (applyAt p x)) → ↥(indices p) :=
    fun i => ⟨i.val, indices_subset p x i.property⟩
  let y (i : ↥(indices p)) := ev x (c i)
  have he : coeffTuple (applyAt p x) = y ∘ f := by
    funext i
    change ((p.map (MvPolynomial.map (ev x))).coeff i.val.1).coeff i.val.2 = _
    rw [coeff_map,MvPolynomial.coeff_map]
    rfl
  have hd : 0 < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  rw [polyHeight,he,div_le_iff₀ hd,mul_assoc,add_mul,div_mul_cancel₀ _ hd.ne',one_mul,
    Finset.sum_mul]
  exact (logHeight_comp_le f y).trans ((tuple_bound y).trans
    (Finset.sum_le_sum fun i _ => h i K x v hv hx))

abbrev Index (k : ℕ) := ℕ × (Fin k →₀ ℕ)

def box (k D : ℕ) : Finset (Fin k →₀ ℕ) :=
  Finset.univ.image (fun v : Fin k → Fin (D+1) =>
    Finsupp.equivFunOnFinite.symm fun i => (v i).val)

def input (k D : ℕ) : Template k (Index k) :=
  ∑ n ∈ Finset.range (D+1), monomial n (∑ m ∈ box k D,
    MvPolynomial.monomial m (MvPolynomial.X (n,m)))

def coordinates (F : Family k K) (i : Index k) := (F.coeff i.1).coeff i.2

omit [NumberField K] in
theorem mem_box {p : Params k K} (h : p.totalDegree ≤ D) : p.support ⊆ box k D := by
  intro m hm
  refine Finset.mem_image.mpr ⟨fun i => ⟨m i, Nat.lt_succ_of_le
    (((MvPolynomial.monomial_le_degreeOf i hm).trans (p.degreeOf_le_totalDegree i)).trans h)⟩,
    Finset.mem_univ _, ?_⟩
  ext
  simp

omit [NumberField K] in
theorem apply_input (F : Family k K) (hD : totalDegree F ≤ D) :
    applyAt (input k D) (coordinates F) = F := by
  simp only [applyAt,input,Polynomial.map_sum,map_monomial,_root_.map_sum,MvPolynomial.map_monomial,
    ev,MvPolynomial.eval₂Hom_X',coordinates]
  simp_rw [← _root_.map_sum (monomial _)]
  let g (n : ℕ) := monomial n (∑ m ∈ box k D, MvPolynomial.monomial m ((F.coeff n).coeff m))
  have hsub : F.support ⊆ Finset.range (D+1) := by
    intro n hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_add_right _ _).trans
      ((Finset.le_sup (f := fun i => i + (F.coeff i).totalDegree) hn).trans hD)))
  rw [← Finset.sum_subset (f := g) hsub (fun n _ hn => by
    simp [g,notMem_support_iff.mp hn])]
  conv_rhs => rw [F.as_sum_support]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hd : (F.coeff n).totalDegree ≤ D := (Nat.le_add_left _ _).trans
    ((Finset.le_sup (f := fun i => i + (F.coeff i).totalDegree) hn).trans hD)
  unfold g
  rw [← Finset.sum_subset (f := fun m => MvPolynomial.monomial m ((F.coeff n).coeff m))
    (mem_box hd) (fun m _ hm => by simp [MvPolynomial.notMem_support_iff.mp hm]),
    ← MvPolynomial.as_sum]

omit [NumberField K] in
theorem normalized_degree {F : Family k K} (h : F ≠ 0) :
    totalDegree (normalized F) = totalDegree F := by
  have hc := inv_ne_zero (pivot_ne h)
  have hs : ((pivot F)⁻¹ • F).support = F.support := by
    ext
    simp [mem_support_iff,hc]
  simp only [normalized,totalDegree,hs,coeff_smul,MvPolynomial.totalDegree,
    MvPolynomial.support_smul_eq hc]

theorem uniform [Fintype ι] (T : ι → Template k (Index k)) :
    ∃ D' : ℕ, 1 ≤ D' ∧ ∃ C : ℝ, 1 ≤ C ∧
      ∀ (K : Type) [Field K] [NumberField K] (F : Family k K), F ≠ 0 → ∀ i,
      let G := applyAt (T i) (coordinates (normalized F))
      totalDegree G ≤ D' ∧ polyHeight G ≤ C * (polyHeight F + 1) := by
  choose A hA h using fun i => height_bound (T i)
  refine ⟨1 + Finset.univ.sup (fun i => deg (T i)), Nat.le_add_right _ _, 1 + ∑ i, A i,
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hA i), ?_⟩
  intro K fld num F hF i
  refine ⟨(degree_bound _ _).trans ((Finset.le_sup (f := fun i => deg (T i))
    (Finset.mem_univ i)).trans (Nat.le_add_left _ _)), ?_⟩
  refine (h i K _ (logHeight (coeffTuple F)) (logHeight_nonneg _)
    (fun j => normalized_bound hF j.1 j.2)).trans ?_
  exact mul_le_mul_of_nonneg_right ((Finset.single_le_sum (f := A)
    (fun j _ => hA j) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))
    (add_nonneg (polyHeight_nonneg F) zero_le_one)

end RPH.Bounds
