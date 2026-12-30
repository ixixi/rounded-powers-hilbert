module

public import RPH.Product
public import Mathlib.Algebra.Group.Subgroup.Finite
public import RPH.Avoid
public import RPH.RationalFrame
public import RPH.Resolvent
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.Algebra.MvPolynomial.Equiv

public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Full permutation actions for independent coefficients and specialization. -/
noncomputable section
open Polynomial Equiv Filter
namespace RPH.Groups

variable {K L : Type} [Field K] [Field L] {d : ℕ}

/-- Every permutation of the roots is induced by a base-field automorphism. -/
def Full (P : Polynomial K) : Prop :=
  ∀ π : Perm (RootSpace P), ∃ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
    ∀ x : RootSpace P, (π x).val = σ x.val

theorem full_transport {P : Polynomial K} {Q : Polynomial L}
    (he : SameAction P Q) (hp : Full P) : Full Q := by
  obtain ⟨e,h,_⟩ := he
  intro π
  obtain ⟨σ,hσ⟩ := hp (e.symm.permCongr π)
  obtain ⟨τ,hτ⟩ := h σ
  refine ⟨τ,fun y => ?_⟩
  obtain ⟨x,rfl⟩ := e.surjective y
  have eq : e.symm.permCongr π x =
      ⟨σ x.val,rootSet_mapsTo σ.toAlgHom x.property⟩ := Subtype.ext (hσ x)
  rw [← hτ,← eq]
  simp [Equiv.permCongr_apply]

/-- It suffices to realize the permutations in any overfield where P splits. -/
theorem full_of_root_model (P : Polynomial K) (L : Type) [Field L] [Algebra K L]
    {I : Type} [Fintype I] (a : I → L) (hi : Function.Injective a)
    (he : P.map (algebraMap K L) = ∏ i, (X-C (a i)))
    (ha : ∀ π : Perm I, ∃ σ : L ≃ₐ[K] L, ∀ i, a (π i) = σ (a i)) :
    P.natDegree = Fintype.card I ∧ P.Separable ∧ Full P := by
  classical
  have hd : P.natDegree = Fintype.card I := by
    rw [← natDegree_map_eq_of_injective (algebraMap K L).injective P,he,
      natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp
  have hs : P.Separable := by
    rw [← separable_map (algebraMap K L),he]
    exact separable_prod_X_sub_C_iff.mpr hi
  have split : (P.map (algebraMap K L)).Splits := by
    rw [he]
    exact Splits.prod fun i _ => Splits.X_sub_C _
  let : Fact ((P.map (algebraMap K L)).Splits) := ⟨split⟩
  let : Fact ((P.map (algebraMap K (AlgebraicClosure K))).Splits) :=
    ⟨IsAlgClosed.splits _⟩
  have hmem (i : I) : a i ∈ P.rootSet L := by
    apply mem_rootSet.mpr
    refine ⟨hs.ne_zero,?_⟩
    rw [aeval_def,← eval_map,he,eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  let b : I → P.rootSet L := fun i => ⟨a i,hmem i⟩
  have bi : Function.Injective b := fun _ _ h => hi (congrArg Subtype.val h)
  have bc : Fintype.card I = Fintype.card ↥(P.rootSet L) := by
    rw [card_rootSet_eq_natDegree hs split,hd]
  let e := Equiv.ofBijective b ((Fintype.bijective_iff_injective_and_card b).mpr ⟨bi,bc⟩)
  let t := Gal.rootsEquivRoots P L (AlgebraicClosure K)
  let u := e.trans t
  refine ⟨hd,hs,?_⟩
  intro π
  obtain ⟨σ,hσ⟩ := ha (u.symm.permCongr π)
  obtain ⟨τ,hτ⟩ := Gal.restrict_surjective P (AlgebraicClosure K) (Gal.restrict P L σ)
  refine ⟨τ,fun x => ?_⟩
  obtain ⟨i,rfl⟩ := u.surjective x
  have eh : e ((u.symm.permCongr π) i) = Gal.restrict P L σ • e i :=
    Subtype.ext ((hσ i).trans (Gal.restrict_smul σ (e i)).symm)
  have ht := congrArg t eh
  rw [← Gal.smul_rootsEquivRoots,← hτ] at ht
  change u (u.symm.permCongr π i) = Gal.restrict P (AlgebraicClosure K) τ • u i at ht
  rw [Equiv.permCongr_apply,Equiv.symm_symm,Equiv.apply_symm_apply] at ht
  exact (congrArg Subtype.val ht).trans (Gal.restrict_smul τ (u i))

/-- Coefficients are indexed from 0, in descending order after the leading 1. -/
def monicFamily {R : Type} [CommRing R] (v : Fin d → R) : Polynomial R :=
  X^d + ∑ i, C (v i) * X^(d-(i.val+1))

theorem monic_map {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (v : Fin d → R) :
    (monicFamily v).map φ = monicFamily (fun i => φ (v i)) := by
  simp [monicFamily,Polynomial.map_sum]

variable {I : Type} [Fintype I]

theorem symmetric_family (hI : Fintype.card I = d) :
    monicFamily (fun i : Fin d => MvPolynomial.esymm I ℚ (i.val+1)) =
      ∏ i : I, (X + C (MvPolynomial.X i)) := by
  rw [MvPolynomial.prod_C_add_X_eq_sum_esymm, hI,Finset.sum_range_succ',
    ← Fin.sum_univ_eq_sum_range, add_comm]
  simp [monicFamily,MvPolynomial.esymm_zero]

abbrev RootField (I : Type) := FractionRing (MvPolynomial I ℚ)

def coeffSubst (I : Type) [Fintype I] (w : Params d ℚ ≃+* Params d ℚ) :
    Params d ℚ →+* RootField I :=
  (algebraMap (MvPolynomial I ℚ) (RootField I)).comp
    (((MvPolynomial.symmetricSubalgebra I ℚ).val.toRingHom.comp
      (MvPolynomial.esymmAlgHom I ℚ d).toRingHom).comp w.toRingHom)

theorem coeff_injective (hI : Fintype.card I = d) (w : Params d ℚ ≃+* Params d ℚ) :
    Function.Injective (coeffSubst I w) := by
  intro x y h
  apply w.injective
  apply MvPolynomial.esymmAlgHom_injective ℚ hI.ge
  apply Subtype.ext
  exact IsFractionRing.injective (MvPolynomial I ℚ) (RootField I) h

def permuteRoots (π : Perm I) : RootField I ≃+* RootField I :=
  IsFractionRing.ringEquivOfRingEquiv (MvPolynomial.renameEquiv ℚ π).toRingEquiv

theorem permute_fixed (w : Params d ℚ ≃+* Params d ℚ) (π : Perm I) (p : Params d ℚ) :
    permuteRoots π (coeffSubst I w p) = coeffSubst I w p := by
  let s := (MvPolynomial.esymmAlgHom I ℚ d) (w p)
  change permuteRoots π (algebraMap _ (RootField I) s.val) = _
  rw [permuteRoots,IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  exact congrArg (algebraMap _ (RootField I)) (show MvPolynomial.rename π s.val = s.val
    from s.property π)

def variableRoot (i : I) : RootField I :=
  -algebraMap (MvPolynomial I ℚ) (RootField I) (MvPolynomial.X i)

theorem generic_full_aux (hI : Fintype.card I = d)
    (v : Fin d → Params d ℚ) (w : Params d ℚ ≃+* Params d ℚ)
    (hw : ∀ i, w (v i) = MvPolynomial.X i) :
    (monicFamily v).natDegree = d ∧ (generic (monicFamily v)).Separable ∧
      Full (generic (monicFamily v)) := by
  let j := IsFractionRing.lift (K := Functions d ℚ) (coeff_injective hI w)
  let : Algebra (Functions d ℚ) (RootField I) := j.toAlgebra
  rw [← generic_degree]
  conv => lhs; rhs; rw [← hI]
  apply full_of_root_model _ (RootField I) variableRoot
  · intro i l e
    exact MvPolynomial.X_injective (IsFractionRing.injective (MvPolynomial I ℚ)
      (RootField I) (neg_injective e))
  · have ej (p : Params d ℚ) :
        j (algebraMap _ (Functions d ℚ) p) = coeffSubst I w p :=
      IsFractionRing.lift_algebraMap _ _
    have hi (i : Fin d) : coeffSubst I w (v i) =
        algebraMap _ (RootField I) (MvPolynomial.esymm I ℚ (i.val+1)) := by
      change algebraMap _ (RootField I) ((MvPolynomial.esymmAlgHom I ℚ d) (w (v i))).val = _
      rw [hw,MvPolynomial.esymmAlgHom_apply,MvPolynomial.aeval_X]
    change (generic (monicFamily v)).map j = _
    rw [generic,monic_map,monic_map]
    simp_rw [ej,hi]
    rw [← monic_map, symmetric_family hI,Polynomial.map_prod]
    simp [variableRoot]
  · intro π
    have comm : (permuteRoots π).toRingHom.comp j = j := by
      apply IsFractionRing.ringHom_ext (A := Params d ℚ)
      intro p
      rw [RingHom.comp_apply]
      unfold j
      rw [IsFractionRing.lift_algebraMap]
      exact permute_fixed w π p
    refine ⟨{ permuteRoots π with commutes' := fun x => DFunLike.congr_fun comm x },?_⟩
    intro i
    change variableRoot (π i) = permuteRoots π (variableRoot i)
    rw [variableRoot,variableRoot,map_neg,permuteRoots,IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    simp

def affine (c b : Fin d → ℤ) (i : Fin d) : Params d ℚ :=
  MvPolynomial.C (c i:ℚ) * MvPolynomial.X i + MvPolynomial.C (b i:ℚ)

/-- The independent affine family, including the unshifted geometric case. -/
theorem affine_full (c b : Fin d → ℤ) (hc : ∀ i, c i ≠ 0) :
    (monicFamily (affine c b)).natDegree = d ∧
      (generic (monicFamily (affine c b))).Separable ∧
      Full (generic (monicFamily (affine c b))) := by
  let u : Fin d → Params d ℚ := fun i =>
    MvPolynomial.C ((c i:ℚ)⁻¹) * (MvPolynomial.X i - MvPolynomial.C (b i:ℚ))
  let f : Params d ℚ →ₐ[ℚ] Params d ℚ := MvPolynomial.aeval (affine c b)
  let g : Params d ℚ →ₐ[ℚ] Params d ℚ := MvPolynomial.aeval u
  have fx (i : Fin d) : f (MvPolynomial.X i) = affine c b i := MvPolynomial.aeval_X _ _
  have gx (i : Fin d) : g (MvPolynomial.X i) = u i := MvPolynomial.aeval_X _ _
  have cf (x : ℚ) : f (MvPolynomial.C x) = MvPolynomial.C x := MvPolynomial.aeval_C _ _
  have cg (x : ℚ) : g (MvPolynomial.C x) = MvPolynomial.C x := MvPolynomial.aeval_C _ _
  have ne (i : Fin d) : (c i:ℚ) ≠ 0 := by exact_mod_cast hc i
  have gf (i : Fin d) : g (affine c b i) = MvPolynomial.X i := by
    rw [affine,map_add,map_mul,cg,cg,gx]
    dsimp only [u]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (ne i), map_one, one_mul, sub_add_cancel]
  have hgf : g.comp f = AlgHom.id ℚ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,fx,gf,AlgHom.id_apply]
  have hfg : f.comp g = AlgHom.id ℚ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,gx,AlgHom.id_apply]
    dsimp only [u]
    rw [map_mul,cf,map_sub,cf,fx,affine,add_sub_cancel_right,← mul_assoc,← map_mul,
      inv_mul_cancel₀ (ne i),map_one,one_mul]
  exact generic_full_aux (Fintype.card_fin d) (affine c b)
    (AlgEquiv.ofAlgHom g f hgf hfg).toRingEquiv gf

def rationalFamily (v : Fin d → ℤ) : Polynomial ℚ := monicFamily fun i => (v i : ℚ)

theorem specialize_affine (c b z : Fin d → ℤ) :
    specialize (monicFamily (affine c b)) z = rationalFamily (fun i => c i*z i + b i) := by
  rw [specialize,monic_map,rationalFamily]
  simp [affine]

def SymmetricGroup (v : Fin d → ℤ) : Prop :=
  (rationalFamily v).natDegree = d ∧ (rationalFamily v).Separable ∧ Full (rationalFamily v)

theorem affine_uniform {a : Fin d → ℝ} (U : Uniform a) (hd : 1 ≤ d)
    (c b : Fin d → ℤ) (hc : ∀ i, c i ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop, ∀ z : Fin d → ℤ,
      logError a m z ≤ ε*m → SymmetricGroup (fun i => c i*z i + b i) := by
  obtain ⟨deg,sep,full⟩ := affine_full c b hc
  obtain ⟨e,he,hN⟩ := U.fixed (monicFamily (affine c b)) (by omega) sep
  refine ⟨e,he,?_⟩
  filter_upwards [hN] with m hm
  intro z hz
  obtain ⟨hd',hs',ht⟩ := hm z hz
  unfold SymmetricGroup
  rw [← specialize_affine]
  exact ⟨hd'.trans deg,hs',full_transport ht full⟩

theorem fixed_perturbations {a : Fin d → ℝ} (U : Uniform a) (hd : 1 ≤ d)
    (c : Fin d → ℤ) (hc : ∀ i, c i ≠ 0)
    (S : Set (Fin d → ℤ)) (hs : S.Finite) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop, ∀ b ∈ S, ∀ z : Fin d → ℤ,
      logError a m z ≤ ε*m → SymmetricGroup (fun i => c i*z i + b i) := by
  classical
  choose e he hN using fun b => affine_uniform U hd c b hc
  have hs' : ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ S, ε ≤ e b := by
    induction S,hs using Set.Finite.induction_on with
    | empty => exact ⟨1,by simp⟩
    | @insert b s _ _ ih =>
      obtain ⟨ε,hε,h⟩ := ih
      refine ⟨min (e b) ε,lt_min (he b) hε,?_⟩
      rintro u (rfl|hu)
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (h u hu)
  obtain ⟨ε,hε,hl⟩ := hs'
  refine ⟨ε,hε,?_⟩
  filter_upwards [(eventually_all_finite hs).mpr (fun b _ => hN b)] with m hm
  intro b hb z hz
  exact hm b hb z (hz.trans (mul_le_mul_of_nonneg_right (hl b hb) (by positivity)))

/-- Flooring each coefficient individually gives finitely many affine shifts,
also for negative coefficients. -/
theorem rounded_symmetric {a : Fin d → ℝ} (U : Uniform a) (hd : 1 ≤ d)
    (c : Fin d → ℤ) (hc : ∀ i, c i ≠ 0) :
    ∀ᶠ m : ℕ in atTop, SymmetricGroup (fun i => ⌊(c i:ℝ) * a i^m⌋) := by
  let S := Set.univ.pi fun i => Set.Icc (-(|c i|+1)) (|c i|+1)
  obtain ⟨ε,hε,hN⟩ := fixed_perturbations U hd c hc S
    (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  filter_upwards [hN] with m hm
  let b : Fin d → ℤ := fun i => ⌊(c i:ℝ) * a i^m⌋ - c i * ⌊a i^m⌋
  have hb : b ∈ S := by
    intro i _
    have aux (x : ℝ) : |(⌊x⌋:ℝ) - x| ≤ 1 := by
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
      exact le_of_lt (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _))
    have hh : |(b i:ℝ)| ≤ |(c i:ℝ)| + 1 := by
      rw [add_comm]
      have eq : (b i:ℝ) = ((⌊(c i:ℝ) * a i^m⌋:ℝ) - (c i:ℝ) * a i^m) -
          (c i:ℝ)*((⌊a i^m⌋:ℝ)- a i^m) := by unfold b; push_cast; ring
      rw [eq]
      refine (abs_sub _ _).trans (add_le_add (aux _) ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (aux _)
    exact_mod_cast abs_le.mp hh
  have h := hm b hb (floorSeq a m) (by rw [logError_floor]; positivity)
  simpa [b,floorSeq] using h

def splitFive : Fin 5 → ℤ := ![-15,85,-225,274,-120]

theorem quintics (U : Uniform (consecutive (3/2) 5)) :
    ∀ᶠ m : ℕ in atTop,
      SymmetricGroup (fun i : Fin 5 => ⌊((3:ℝ)/2)^((i.val+1)*m)⌋) ∧
      SymmetricGroup (fun i : Fin 5 => ⌊(splitFive i:ℝ)*((3:ℝ)/2)^((i.val+1)*m)⌋) := by
  have h₁ := rounded_symmetric U (by decide) (fun _ => 1) (by simp)
  have h₂ := rounded_symmetric U (by decide) splitFive (by decide)
  simpa [consecutive,pow_mul] using h₁.and h₂

/-- End-to-end application check. The three arguments are separate
unproved arithmetic and geometric inputs to the uniform theorem. -/
theorem quintics_from_bridge
    (hreg : RationalFrame.threeHalves.Good → RegularSpecializations (consecutive (3/2) 5))
    (hroot : RationalFrame.threeHalves.Good → RootExclusion (consecutive (3/2) 5))
    (hr : ∀ B D, 1 ≤ B → 1 ≤ D → ResolventConstruction 5 B D) :
    ∀ᶠ m : ℕ in atTop,
      SymmetricGroup (fun i : Fin 5 => ⌊((3:ℝ)/2)^((i.val+1)*m)⌋) ∧
      SymmetricGroup (fun i : Fin 5 => ⌊(splitFive i:ℝ)*((3:ℝ)/2)^((i.val+1)*m)⌋) :=
  quintics (uniform_from_resolvents (hreg RationalFrame.good) (hroot RationalFrame.good) hr)

open Topology

theorem floor_scaled_limit (x c : ℝ) (hx : 1 < x) :
    Tendsto (fun m : ℕ => (⌊c * x^m⌋:ℝ) / x^m) atTop (𝓝 c) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun m => norm_nonneg _) _ (tendsto_pow_atTop_atTop_of_one_lt hx).inv_tendsto_atTop
  intro m
  have hp : 0 < x^m := by positivity
  rw [Real.norm_eq_abs, div_sub' hp.ne',mul_comm (x^m) c,abs_div,abs_of_pos hp,Pi.inv_apply,← one_div]
  refine div_le_div_of_nonneg_right ?_ hp.le
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  exact le_of_lt (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _))

def scaled (x : ℝ) (c : Fin d → ℤ) (m : ℕ) (t : ℝ) : ℝ :=
  t^d + ∑ i, ((⌊(c i:ℝ) * (x^(i.val+1))^m⌋:ℝ) / (x^(i.val+1))^m) * t^(d-(i.val+1))

def limitPoly (c : Fin d → ℤ) (t : ℝ) : ℝ :=
  t^d + ∑ i, (c i:ℝ)*t^(d-(i.val+1))

theorem scaled_limit {x : ℝ} (hx : 1 < x) (c : Fin d → ℤ) (t : ℝ) :
    Tendsto (fun m => scaled x c m t) atTop (𝓝 (limitPoly c t)) :=
  tendsto_const_nhds.add (tendsto_finsetSum _ (fun i _ =>
    (floor_scaled_limit _ _ (one_lt_pow₀ hx (Nat.succ_ne_zero i.val))).mul_const _))

def rounded (x : ℝ) (c : Fin d → ℤ) (m : ℕ) : Fin d → ℤ :=
  fun i => ⌊(c i:ℝ)*(x^(i.val+1))^m⌋

theorem scaled_eval {x : ℝ} (hx : 1 < x) (c : Fin d → ℤ) (m : ℕ) (t : ℝ) :
    aeval (x^m*t) (rationalFamily (rounded x c m)) = (x^m)^d * scaled x c m t := by
  simp only [rationalFamily,monicFamily,rounded,map_add,map_sum,map_mul,map_pow,aeval_X,
    map_intCast,scaled,mul_add,Finset.mul_sum,mul_pow]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show (x^(i.val+1))^m = (x^m)^(i.val+1) by rw [← pow_mul,← pow_mul,mul_comm]]
  have e : (x^m)^d = (x^m)^(d-(i.val+1)) * (x^m)^(i.val+1) := by
    rw [← pow_add,Nat.sub_add_cancel i.isLt]
  rw [e]
  have hp : (x^m)^(i.val+1) ≠ 0 := by positivity
  field_simp

/-- Stability of a sign change under the scaled perturbation. -/
theorem persistent_interval {x : ℝ} (hx : 1 < x) (c : Fin d → ℤ)
    (u v : ℝ) (h : u ≤ v) (hs : limitPoly c u * limitPoly c v < 0) :
    ∀ᶠ m : ℕ in atTop, ∃ t ∈ Set.Icc u v, scaled x c m t = 0 := by
  filter_upwards [((scaled_limit hx c u).mul (scaled_limit hx c v)).eventually
    (gt_mem_nhds hs)] with m hm
  have hc : Continuous (scaled x c m) :=
    (continuous_id.pow _).add (continuous_finsetSum _ (fun _ _ =>
      continuous_const.mul (continuous_id.pow _)))
  rcases mul_neg_iff.mp hm with h₁ | h₂
  · exact intermediate_value_Icc' h hc.continuousOn ⟨h₁.2.le,h₁.1.le⟩
  · exact intermediate_value_Icc h hc.continuousOn ⟨h₂.1.le,h₂.2.le⟩

def DistinctRealRoots (v : Fin d → ℤ) : Prop :=
  ∃ r : Fin d → ℝ, Function.Injective r ∧ ∀ i, aeval (r i) (rationalFamily v) = 0

theorem real_roots {x : ℝ} (hx : 1 < x) (c : Fin d → ℤ)
    (u v : Fin d → ℝ) (hu : ∀ i, u i ≤ v i)
    (hd : ∀ i j, i < j → v i < u j)
    (hs : ∀ i, limitPoly c (u i) * limitPoly c (v i) < 0) :
    ∀ᶠ m : ℕ in atTop, DistinctRealRoots (rounded x c m) := by
  filter_upwards [eventually_all.mpr (fun i => persistent_interval hx c (u i) (v i) (hu i)
    (hs i))] with m hm
  choose t ht hzero using hm
  have hsm : StrictMono t := fun i j hij => (ht i).2.trans_lt ((hd i j hij).trans_le (ht j).1)
  refine ⟨fun i => x^m*t i, fun i j h => hsm.injective
    (mul_left_cancel₀ (show x^m ≠ 0 by positivity) h),fun i => ?_⟩
  rw [scaled_eval hx,hzero,mul_zero]

/-- Five disjoint sign-change intervals, independent of m. -/
theorem split_five_real {x : ℝ} (hx : 1 < x) :
    ∀ᶠ m : ℕ in atTop, DistinctRealRoots (rounded x splitFive m) := by
  apply real_roots hx splitFive (fun i => (i.val:ℝ)+3/4) (fun i => (i.val:ℝ)+5/4)
  · intro i; linarith
  · intro i j hij
    have he : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
    linarith
  · intro i
    fin_cases i <;> norm_num [splitFive,limitPoly,Fin.sum_univ_succ]

/-- Finite-certificate group theory, separated from the factorization
certificates and the Frobenius comparison. -/
theorem quintic_cycle_test {α : Type} [DecidableEq α] [Fintype α]
    (hcard : Fintype.card α = 5) (G : Subgroup (Perm α)) {s t : Perm α}
    (hs : s ∈ G) (ht : t ∈ G) (es : s.cycleType = {5}) (et : t.cycleType = {2,3}) :
    G = ⊤ := by
  have hc : s.IsCycle := Perm.card_cycleType_eq_one.mp (by simp [es])
  have hf : s.support = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [← Perm.sum_cycleType,es,hcard]; simp)
  obtain ⟨u,v,e,hdis,hu,hsu⟩ := Perm.mem_cycleType_iff.mp
    (show 2 ∈ t.cycleType by simp [et])
  have hv : v.IsThreeCycle := by
    rw [e,hdis.cycleType_mul,hu.cycleType,hsu] at et
    exact add_left_cancel (show ({2} : Multiset ℕ) + v.cycleType = {2} + {3} from et)
  have ht3 : t^3 = u := by
    have hv3 : v^3 = 1 := by rw [← hv.orderOf,pow_orderOf_eq_one]
    have hu2 : u^2 = 1 := by rw [← hsu,← hu.orderOf,pow_orderOf_eq_one]
    rw [e,hdis.commute.mul_pow,hv3,pow_succ,hu2,one_mul,mul_one]
  have hswap := Perm.card_support_eq_two.mp hsu
  have hprim : (Fintype.card α).Prime := by rw [hcard]; decide
  apply top_unique
  rw [← Perm.closure_prime_cycle_swap hprim hc hf hswap]
  apply (Subgroup.closure_le _).mpr
  exact Set.insert_subset_iff.mpr ⟨hs, Set.singleton_subset_iff.mpr (ht3 ▸ G.pow_mem ht 3)⟩

/-- Group-theoretic induction from lower degrees to all shifts at a new degree. -/
theorem product_step {A : Type} [Group A] {I : Type} [Finite I] [DecidableEq I]
    {B : I → Type} [∀ i, Finite (B i)] [∀ i, DecidableEq (B i)]
    (H : Subgroup (A × ((i : I) → Perm (B i))))
    (old : ∀ a : A, ∃ b, (a,b) ∈ H)
    (edges : ∀ i, ∃ E : B i → B i → Prop, Product.Connected E ∧
      ∀ j k, E j k → (1,Pi.mulSingle i (swap j k)) ∈ H) : H = ⊤ := by
  let G := H.comap (MonoidHom.inr A ((i : I) → Perm (B i)))
  have hn (b : (i : I) → Perm (B i)) : (1,b) ∈ H := by
    change b ∈ G
    apply Subgroup.pi_mem_of_mulSingle_mem
    intro i
    obtain ⟨E,C,h⟩ := edges i
    let T := G.comap (MonoidHom.mulSingle (fun j => Perm (B j)) i)
    have ht (j k : B i) : swap j k ∈ T := by
      induction C j k with
      | refl => rw [swap_self]; exact T.one_mem
      | @tail u v _ he ih =>
        refine SubmonoidClass.swap_mem_trans T ih ?_
        rcases he with he | he
        · exact h u v he
        · rw [swap_comm]; exact h v u he
    change b i ∈ T
    exact (b i).swap_induction_on T.one_mem fun _ j k _ ih => T.mul_mem (ht j k) ih
  apply top_unique
  rintro ⟨a,b⟩ _
  obtain ⟨c,hc⟩ := old a
  simpa [Prod.mk_mul_mk] using H.mul_mem hc (hn (c⁻¹*b))

end RPH.Groups
