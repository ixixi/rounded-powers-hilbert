module

public import RPH.Avoid
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section


/-! Rational affine combinations of tuples and the polynomial-thin presentation. -/
noncomputable section
open Polynomial Matrix
namespace RPH.Linear

variable {k l : ℕ}

/-- A factor whose degree falls to zero after specialization must have had
degree zero already if total degree in the root variable is preserved. -/
theorem unit_factor {R K : Type} [CommRing R] [IsDomain R] [Field K]
    (φ : R →+* K) (p q : Polynomial R) (hp : (p*q).IsPrimitive)
    (he : ((p*q).map φ).natDegree = (p*q).natDegree)
    (hu : IsUnit (p.map φ)) : IsUnit p := by
  have hn := hp.ne_zero
  rw [mul_ne_zero_iff] at hn
  have h₁ := natDegree_mul_le (p := p.map φ) (q := q.map φ)
  rw [← Polynomial.map_mul, he, natDegree_mul hn.1 hn.2,
    natDegree_eq_zero_of_isUnit hu] at h₁
  have h₂ : (q.map φ).natDegree ≤ q.natDegree := natDegree_map_le
  have hz : p.natDegree = 0 := by omega
  have pc := eq_C_of_natDegree_eq_zero hz
  rw [pc,isUnit_C]
  exact hp _ (pc ▸ dvd_mul_right p q)

section Pullback
variable {L : Type} [Field L]

/-- A possibly nonmonic and nonprimitive family is generically irreducible
if it has an irreducible specialization of the same degree. -/
theorem generic_of_specialization {K : Type} [Field K] (φ : Params k L →+* K)
    (F : Family k L) (hd : (F.map φ).natDegree = F.natDegree)
    (hi : Irreducible (F.map φ)) : Irreducible (generic F) := by
  classical
  let : NormalizedGCDMonoid (Params k L) := Classical.arbitrary _
  have hn : φ F.content ≠ 0 := by
    intro h
    apply hi.ne_zero
    rw [F.eq_C_content_mul_primPart,Polynomial.map_mul,Polynomial.map_C,h,map_zero,zero_mul]
  have hp : Irreducible (F.primPart.map φ) := by
    rw [F.eq_C_content_mul_primPart,Polynomial.map_mul,Polynomial.map_C,
      irreducible_mul_iff] at hi
    exact hi.elim (fun h => (h.1.not_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hn))).elim)
      And.left
  have hpdeg : (F.primPart.map φ).natDegree = F.primPart.natDegree := by
    rw [natDegree_primPart,← hd]
    conv_rhs => rw [F.eq_C_content_mul_primPart,Polynomial.map_mul,
      Polynomial.map_C,natDegree_C_mul hn]
  have hpr : Irreducible F.primPart := by
    refine ⟨fun h => hp.not_isUnit (h.map (mapRingHom φ)),?_⟩
    intro p q eq
    have hprim := F.isPrimitive_primPart
    rw [eq] at hp hpdeg hprim
    rw [Polynomial.map_mul] at hp
    rcases irreducible_mul_iff.mp hp with h|h
    · right
      rw [mul_comm] at hprim hpdeg
      exact unit_factor φ q p hprim hpdeg h.2
    · left
      exact unit_factor φ p q hprim hpdeg h.2
  rw [generic,F.eq_C_content_mul_primPart,Polynomial.map_mul,Polynomial.map_C,
    irreducible_mul_iff]
  refine .inr ⟨(F.isPrimitive_primPart.irreducible_iff_irreducible_map_fraction_map).mp hpr,
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr ?_)⟩
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (fun h => hn (by rw [h,map_zero]))

/-- A polynomial retraction suffices to pull back all type-II presentations. -/
theorem generic_pullback (f : Params l L →+* Params k L)
    (r : Params k L →+* Params l L) (hr : r.comp f = RingHom.id _)
    (F : Family l L) (hi : Irreducible (generic F)) :
    Irreducible (generic (F.map f)) := by
  let φ := (algebraMap _ (Functions l L)).comp r
  have he : (F.map f).map φ = generic F := by
    rw [Polynomial.map_map, RingHom.comp_assoc, hr, RingHom.comp_id]
    rfl
  apply generic_of_specialization φ
  · rw [he,generic_degree]
    apply le_antisymm _ natDegree_map_le
    exact (show F.natDegree = ((F.map f).map φ).natDegree by rw [he,generic_degree]).le.trans
      natDegree_map_le
  · rwa [he]

def pull (A : Matrix (Fin l) (Fin k) L) (b : Fin l → L) : Params l L →+* Params k L :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i =>
    (∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j) + MvPolynomial.C (b i))

theorem section_pull (A : Matrix (Fin l) (Fin k) L) (b : Fin l → L)
    (B : Matrix (Fin k) (Fin l) L) (h : A*B = 1) :
    ∃ r : Params k L →+* Params l L, r.comp (pull A b) = RingHom.id _ := by
  refine ⟨MvPolynomial.eval₂Hom MvPolynomial.C (fun j =>
    ∑ i, MvPolynomial.C (B j i) * (MvPolynomial.X i - MvPolynomial.C (b i))),?_⟩
  apply MvPolynomial.ringHom_ext
  · intro q
    simp [pull]
  · intro i
    simp only [RingHom.comp_apply, pull, MvPolynomial.eval₂Hom_X',
      MvPolynomial.eval₂Hom_C, map_add, map_sum, map_mul, RingHom.id_apply]
    simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← map_sum, ← Matrix.mul_apply, h, Matrix.one_apply]
    simp

end Pullback

def ratVec (v : Fin k → ℤ) : Fin k → ℚ := fun i => (v i : ℚ)

theorem eval_pull (A : Matrix (Fin l) (Fin k) ℚ) (b : Fin l → ℚ)
    (v : Fin k → ℤ) (w : Fin l → ℤ) (hw : ratVec w = A.mulVec (ratVec v) + b) :
    (MvPolynomial.eval (ratVec v)).comp (pull A b) = MvPolynomial.eval (ratVec w) := by
  apply MvPolynomial.ringHom_ext
  · intro q
    simp [pull]
  · intro i
    simp [hw,pull,Matrix.mulVec,dotProduct]

theorem thin_pull (A : Matrix (Fin l) (Fin k) ℚ) (b : Fin l → ℚ)
    (hs : Function.Surjective A.mulVec) {T : Set (Fin l → ℤ)} (ht : PolyThin ℚ T) :
    PolyThin ℚ {v : Fin k → ℤ | ∃ w ∈ T, ratVec w = A.mulVec (ratVec v) + b} := by
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hs
  obtain ⟨r,hr⟩ := section_pull A b B hB
  have inj : Function.Injective (pull A b) :=
    Function.LeftInverse.injective (g := r) (fun y => DFunLike.congr_fun hr y)
  induction ht with
  | closed P hP =>
    refine .subset (.closed (pull A b P) ((map_ne_zero_iff _ inj).mpr hP)) ?_
    rintro v ⟨w,hw,he⟩
    exact (DFunLike.congr_fun (eval_pull A b v w he) P).trans hw
  | cover F hi hd =>
    refine .subset (.cover (F.map (pull A b)) (generic_pullback _ _ hr _ hi)
      (by rwa [natDegree_map_eq_of_injective inj])) ?_
    rintro v ⟨w,⟨y,hy⟩,he⟩
    refine ⟨y,?_⟩
    change ((F.map (pull A b)).map (MvPolynomial.eval (ratVec v))).IsRoot y
    rw [Polynomial.map_map, eval_pull A b v w he]
    exact hy
  | union _ _ h₁ h₂ =>
    refine .subset (.union h₁ h₂) ?_
    rintro v ⟨w,hw,he⟩
    exact hw.imp (fun z => ⟨w,z,he⟩) (fun z => ⟨w,z,he⟩)
  | subset _ hst ih =>
    refine .subset ih ?_
    rintro v ⟨w,hw,he⟩
    exact ⟨w,hst hw,he⟩

def linearForm (f : (Fin l → ℚ) →ₗ[ℚ] ℚ) (r : ℚ) : Params l ℚ :=
  (∑ i, MvPolynomial.X i * MvPolynomial.C (f (Pi.single i 1))) - MvPolynomial.C r

theorem eval_form (f : (Fin l → ℚ) →ₗ[ℚ] ℚ) (r : ℚ) (y : Fin l → ℚ) :
    MvPolynomial.eval y (linearForm f r) = f y - r := by
  simp [linearForm]
  conv_rhs => rw [pi_eq_sum_univ' y]
  simp [map_sum,smul_eq_mul]

theorem form_nonzero (f : (Fin l → ℚ) →ₗ[ℚ] ℚ) (hf : f ≠ 0) (r : ℚ) :
    linearForm f r ≠ 0 := by
  intro he
  have h (y : Fin l → ℚ) : f y = r :=
    sub_eq_zero.mp (by rw [← eval_form,he,map_zero])
  have h0 := h 0
  rw [map_zero] at h0
  exact hf (LinearMap.ext fun y => (h y).trans h0.symm)

theorem finite_on_hyperplanes {w : ℕ → Fin l → ℤ} (hw : PolyUH ℚ w)
    (f : (Fin l → ℚ) →ₗ[ℚ] ℚ) (hf : f ≠ 0) (r : ℚ) :
    {m | f (ratVec (w m)) = r}.Finite := by
  refine (hw _ (.closed _ (form_nonzero f hf r))).subset ?_
  intro m hm
  change MvPolynomial.eval (ratVec (w m)) (linearForm f r) = 0
  exact (eval_form _ _ _).trans (sub_eq_zero.mpr hm)

def offset (A : Matrix (Fin l) (Fin k) ℚ)
    (z : ℕ → Fin k → ℤ) (w : ℕ → Fin l → ℤ) (m : ℕ) : Fin l → ℚ :=
  ratVec (w m) - A.mulVec (ratVec (z m))

theorem affine_criterion {z : ℕ → Fin k → ℤ} {w : ℕ → Fin l → ℤ}
    (hz : PolyUH ℚ z) (A : Matrix (Fin l) (Fin k) ℚ)
    (hb : (Set.range (offset A z w)).Finite) :
    PolyUH ℚ w ↔ A.rank = l := by
  have hfull := Matrix.mulVec_surjective_iff_rank_eq_card (M := A)
  rw [Fintype.card_fin] at hfull
  rw [← hfull]
  constructor
  · intro hw
    by_contra hn
    have hr : A.mulVecLin.range < ⊤ :=
      lt_top_iff_ne_top.mpr fun he => hn (LinearMap.range_eq_top.mp he)
    obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_lt_top _ hr
    have h := hb.biUnion fun b _ => finite_on_hyperplanes hw f hf (f b)
    apply Set.infinite_univ (α := ℕ)
    apply h.subset
    intro m _
    refine Set.mem_biUnion (Set.mem_range_self m) ?_
    have h₀ : f (A.mulVec (ratVec (z m))) = 0 :=
      LinearMap.mem_ker.mp (hker ⟨ratVec (z m),rfl⟩)
    simp [offset,h₀]
  · intro hs T ht
    have h := hb.biUnion fun b _ => hz _ (thin_pull A b hs ht)
    refine h.subset ?_
    intro m hm
    refine Set.mem_biUnion (Set.mem_range_self m) ⟨w m,hm,?_⟩
    simp [offset]

open scoped nonZeroDivisors

/-- A bounded sequence in a rational lattice has finite range. -/
theorem finite_scaled {a : ℕ → ℚ} (d : ℤ) (hd : d ≠ 0)
    (hi : ∀ m, ∃ n : ℤ, (n:ℚ) = d * a m) (C : ℝ) (hb : ∀ m, |(a m:ℝ)| ≤ C) :
    (Set.range a).Finite := by
  choose n hn using hi
  obtain ⟨B,hB⟩ := exists_int_gt (|(d:ℝ)| * C)
  refine ((Set.finite_Icc (-B) B).image (fun t : ℤ => (t:ℚ)/d)).subset ?_
  rintro _ ⟨m,rfl⟩
  refine ⟨n m,?_,?_⟩
  · have h : |(n m:ℝ)| ≤ (B:ℝ) := by
      have hc : (n m:ℝ) = (d:ℝ) * (a m:ℝ) := by exact_mod_cast hn m
      rw [hc,abs_mul]
      exact (mul_le_mul_of_nonneg_left (hb m) (abs_nonneg _)).trans hB.le
    exact_mod_cast (abs_le.mp h)
  · dsimp only
    rw [hn]
    exact mul_div_cancel_left₀ _ (by exact_mod_cast hd)

theorem finite_offset {z : ℕ → Fin k → ℤ} {w : ℕ → Fin l → ℤ}
    (A : Matrix (Fin l) (Fin k) ℚ)
    (hb : ∀ i, ∃ C : ℝ, ∀ m, |(offset A z w m i:ℝ)| ≤ C) :
    (Set.range (offset A z w)).Finite := by
  have hfin : ∀ i, (Set.range fun m => offset A z w m i).Finite := by
    intro i
    obtain ⟨c,hc⟩ := hb i
    obtain ⟨⟨d,hd⟩,hd'⟩ :=
      IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) (A i)
    have hdi : ∀ j, ∃ n : ℤ, (n:ℚ) = (d:ℚ)*A i j := by
      intro j
      obtain ⟨n,hn⟩ := hd' j
      exact ⟨n,by simpa [Algebra.smul_def] using hn⟩
    choose t ht using hdi
    refine finite_scaled d (mem_nonZeroDivisors_iff_ne_zero.mp hd) ?_ c hc
    intro m
    refine ⟨d*w m i - ∑ j, t j * z m j,?_⟩
    simp [offset,ratVec,Matrix.mulVec,dotProduct,ht,mul_sub,Finset.mul_sum,mul_assoc]
  apply (Set.Finite.pi hfin).subset
  rintro _ ⟨m,rfl⟩
  exact fun i _ => ⟨m,rfl⟩

def RoundedCombination (A : Matrix (Fin l) (Fin k) ℚ)
    (a : Fin k → ℝ) (w : ℕ → Fin l → ℤ) : Prop :=
  ∀ i, ∃ C : ℝ, ∀ m, |(w m i:ℝ) - ∑ j, (A i j:ℝ) * a j ^ m| ≤ C

theorem rounded_offset (A : Matrix (Fin l) (Fin k) ℚ)
    (a : Fin k → ℝ) (w : ℕ → Fin l → ℤ) (hw : RoundedCombination A a w) :
    (Set.range (offset A (floorSeq a) w)).Finite := by
  apply finite_offset
  intro i
  obtain ⟨c,hc⟩ := hw i
  refine ⟨c + ∑ j, |(A i j:ℝ)|,?_⟩
  intro m
  have he : (offset A (floorSeq a) w m i:ℝ) =
      ((w m i:ℝ) - ∑ j, (A i j:ℝ) * a j ^ m) +
       ∑ j, (A i j:ℝ) * (a j ^ m - ⌊a j ^ m⌋) := by
    simp [offset,ratVec,Matrix.mulVec,dotProduct,floorSeq]
    simp only [Int.fract,mul_sub,Finset.sum_sub_distrib]
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add (hc m) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [Int.lt_floor_add_one (a j ^ m)])

/-- The only arithmetic input here is avoidance for the original tuple. -/
theorem rounded_criterion (A : Matrix (Fin l) (Fin k) ℚ)
    (a : Fin k → ℝ) (w : ℕ → Fin l → ℤ) (hw : RoundedCombination A a w)
    (ha : PolyUH ℚ (floorSeq a)) : PolyUH ℚ w ↔ A.rank = l :=
  affine_criterion ha A (rounded_offset A a w hw)

/-- Matrix of the positive-degree coefficients. -/
def coeffMatrix (k : ℕ) (P : Fin l → Polynomial ℚ) : Matrix (Fin l) (Fin k) ℚ :=
  Matrix.of fun i j => (P i).coeff (j.val+1)

theorem rank_coeff_iff (P : Fin l → Polynomial ℚ) (hp : ∀ i, (P i).natDegree ≤ k) :
    (coeffMatrix k P).rank = l ↔
      LinearIndependent ℚ (fun i : Option (Fin l) => i.elim (1 : Polynomial ℚ) P) := by
  have hline : (coeffMatrix k P).rank = l ↔ LinearIndependent ℚ (coeffMatrix k P).row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin,
      Matrix.rank_eq_finrank_span_row]
    exact eq_comm
  rw [hline,Fintype.linearIndependent_iff,Fintype.linearIndependent_iff]
  constructor
  · intro h g hg
    rw [Fintype.sum_option] at hg
    have e : ∑ i, g (some i) • (coeffMatrix k P).row i = 0 := by
      funext j
      have hc := congrArg (fun p : Polynomial ℚ => p.coeff (j.val+1)) hg
      simpa [Finset.sum_apply, coeffMatrix, coeff_smul, finsetSum_coeff, coeff_one]
        using hc
    have h0 := h _ e
    rintro (_|i)
    · have hc := congrArg (fun p : Polynomial ℚ => p.coeff 0) hg
      simpa [h0] using hc
    · exact h0 i
  · intro h g hg
    let a : ℚ := -(∑ i, g i * (P i).coeff 0)
    let f : Option (Fin l) → ℚ := fun i => i.elim a g
    have hf : ∑ i : Option (Fin l), f i • i.elim (1 : Polynomial ℚ) P = 0 := by
      rw [Fintype.sum_option]
      ext n
      change (a • (1 : Polynomial ℚ) + ∑ i, g i • P i).coeff n = _
      simp only [coeff_add,coeff_smul,finsetSum_coeff,coeff_one,smul_eq_mul,coeff_zero]
      cases n with
      | zero => simp [a]
      | succ n =>
        by_cases e : n < k
        · have hc := congrFun hg ⟨n,e⟩
          simpa [Finset.sum_apply,coeffMatrix] using hc
        · have hz (i : Fin l) : (P i).coeff (n+1) = 0 :=
            coeff_eq_zero_of_natDegree_lt (by have := hp i; omega)
          simp [hz]
    intro i
    exact h f hf (some i)

theorem polynomial_sum (x : ℝ) (m : ℕ) (p : Polynomial ℚ) (hp : p.natDegree ≤ k) :
    aeval (x^m) p =
      (∑ j : Fin k, (p.coeff (j.val+1):ℝ) * (consecutive x k j)^m) + (p.coeff 0:ℝ) := by
  rw [aeval_def,eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hp),Finset.sum_range_succ',
    ← Fin.sum_univ_eq_sum_range]
  simp [consecutive,← pow_mul,mul_comm m]

/-- The error can absorb the constant term and any bounded remainders. -/
theorem polynomial_part_criterion (x : ℝ) (P : Fin l → Polynomial ℚ)
    (hp : ∀ i, (P i).natDegree ≤ k) (w : ℕ → Fin l → ℤ)
    (hw : ∀ i, ∃ C : ℝ, ∀ m, |(w m i:ℝ) - aeval (x^m) (P i)| ≤ C)
    (ha : PolyUH ℚ (floorSeq (consecutive x k))) :
    PolyUH ℚ w ↔ LinearIndependent ℚ
      (fun i : Option (Fin l) => i.elim (1 : Polynomial ℚ) P) := by
  rw [← rank_coeff_iff P hp]
  apply rounded_criterion _ _ _ _ ha
  intro i
  obtain ⟨c,hc⟩ := hw i
  refine ⟨c + |((P i).coeff 0:ℝ)|,?_⟩
  intro m
  have hb := (abs_add_le ((w m i:ℝ) - aeval (x^m) (P i)) ((P i).coeff 0:ℝ)).trans
    (add_le_add (hc m) le_rfl)
  rw [polynomial_sum x m _ (hp i),← sub_sub, sub_add_cancel] at hb
  exact hb

theorem polynomial_floor_criterion (x : ℝ) (P : Fin l → Polynomial ℚ)
    (hp : ∀ i, (P i).natDegree ≤ k)
    (ha : PolyUH ℚ (floorSeq (consecutive x k))) :
    PolyUH ℚ (fun m i => ⌊aeval (x^m) (P i)⌋) ↔ LinearIndependent ℚ
      (fun i : Option (Fin l) => i.elim (1 : Polynomial ℚ) P) := by
  apply polynomial_part_criterion x P hp _ _ ha
  intro i
  refine ⟨1, fun m => ?_⟩
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  exact le_of_lt (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _))

open Filter Topology

/-- Proper fractions tend to zero along powers, including when a denominator
vanishes at finitely many initial terms. -/
theorem proper_fraction_limit {x : ℝ} (hx : 1 < x) (s q : Polynomial ℚ) (hq : q ≠ 0) :
    Tendsto (fun m : ℕ => aeval (x^m) s / aeval (x^m) q - aeval (x^m) (s/q))
      atTop (𝓝 0) := by
  let ι := algebraMap ℚ ℝ
  have hdeg : ((s%q).map ι).degree < (q.map ι).degree := by
    rw [degree_map_eq_of_injective ι.injective,degree_map_eq_of_injective ι.injective]
    exact degree_mod_lt s hq
  have hlim := (div_tendsto_atTop_zero_of_degree_lt _ _ hdeg).comp
    (tendsto_pow_atTop_atTop_of_one_lt hx)
  have hq' : q.map ι ≠ 0 := by
    intro h
    exact hq ((map_injective ι ι.injective) (h.trans (Polynomial.map_zero _).symm))
  apply hlim.congr'
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hx).eventually
    (eventually_atTop_not_isRoot _ hq')] with m hm
  have he : aeval (x^m) q ≠ 0 := by
    simpa [IsRoot.def,eval_map,aeval_def,ι] using hm
  have hdiv := congrArg (aeval (x^m)) (EuclideanDomain.mod_add_div s q)
  rw [map_add,map_mul] at hdiv
  change eval (x^m) ((s%q).map ι) / eval (x^m) (q.map ι) = _
  rw [eval_map,eval_map]
  change aeval (x^m) (s%q) / aeval (x^m) q = _
  rw [← hdiv, add_div, mul_div_cancel_left₀ _ he,add_sub_cancel_right]

theorem rational_floor_criterion {x : ℝ} (hx : 1 < x)
    (s q : Fin l → Polynomial ℚ) (hq : ∀ i, q i ≠ 0)
    (hp : ∀ i, (s i / q i).natDegree ≤ k)
    (ha : PolyUH ℚ (floorSeq (consecutive x k))) :
    PolyUH ℚ (fun m i => ⌊aeval (x^m) (s i) / aeval (x^m) (q i)⌋) ↔
      LinearIndependent ℚ (fun i : Option (Fin l) =>
        i.elim (1 : Polynomial ℚ) (fun j => s j / q j)) := by
  apply polynomial_part_criterion x (fun j => s j / q j) hp _ _ ha
  intro i
  obtain ⟨B,hB⟩ := (proper_fraction_limit hx (s i) (q i) (hq i)).abs.bddAbove_range
  refine ⟨1+B,?_⟩
  intro m
  let y := aeval (x^m) (s i) / aeval (x^m) (q i)
  have he : |(⌊y⌋:ℝ)-y| ≤ 1 := by
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    exact le_of_lt (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _))
  exact (abs_sub_le (⌊y⌋:ℝ) y _).trans (add_le_add he (hB (Set.mem_range_self m)))

end RPH.Linear
