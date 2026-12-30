module

public import RPH.GapDelta
public import RPH.SimplePrimeGap
public import RPH.SimplePrimeSubstitution
public import RPH.Survivors

@[expose] public section


/-! One free coordinate and one projected coordinate.  The square of the
free variable has coefficient -1 for every shift. -/
noncomputable section
open NumberField Finset RPH.Moving RPH.Weighted RPH.Projection RPH.Laurent
open RPH.GenericLaurent RPH.GenericBack RPH.Survivors AddMonoidAlgebra
open scoped Classical
namespace RPH.SimplePrime.Gap

variable {K : Type} [Field K] [NumberField K] {W : Submodule K (Fin 2 → K)}
  {c : ℕ} {a : ℕ → Fin 2 → ℝ}

theorem half_recover (P : Split W 1 1) (hP : P.π = pick 2 (by decide : 0 < 2))
    (hi : P.pick 0 = 0) {D : Type} [CommRing D] (φ : K →+* D)
    (Y Z : Fin 1 → D) :
    recover P φ Y Z 0 = Z 0 ∧ recover P φ Y Z 1 = Y 0 := by
  have hu (y z : Fin 1 → K) : undo P (y,z) 0 = z 0 ∧ undo P (y,z) 1 = y 0 := by
    have h : (P.π.prod (LinearMap.funLeft K K P.pick)) (undo P (y,z)) = (y,z) :=
      LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _ P.pair) (y,z)
    have e : undo P (y,z) (P.pick 0) = z 0 := congrFun (congrArg Prod.snd h) 0
    rw [hi] at e
    rw [hP] at h
    exact ⟨e,congrFun (congrArg Prod.fst h) 0⟩
  simp [recover,(hu _ _).1,(hu _ _).2]

def squareIndex (s : ℕ) : Exponent s 1 :=
  let z := exponent (0 : Fin s → ℤ) (Pi.single (0 : Fin 1) 1)
  z + z

theorem squareIndex_ne {s : ℕ} (u : Fin s → ℤ) : exponent u 0 ≠ squareIndex s := by
  intro h
  have hh := congrArg (fun i : Exponent s 1 => (ofLex i).2 0) h
  change (0 : ℕ) = ((Pi.single 0 1 + Pi.single 0 1) : Fin 1 → ℕ) 0 at hh
  have hne : ((Pi.single 0 1 + Pi.single 0 1) : Fin 1 → ℕ) 0 ≠ 0 := by
    simp
  exact hne hh.symm

variable (f : LocalFrame a K) (P : Split (f.W c) 1 1)
    (hP : P.π = pick 2 (by decide : 0 < 2)) (hi : P.pick 0 = 0)

def half (b : Fin 1 → K) : RingOf K f.s 1 :=
  substitution f P (RingHom.id K) b (MvPolynomial.map (algebraMap ℤ K) gapPoly)

include hP hi in
theorem half_eq (b : Fin 1 → K) :
    half f P b = (∑ u ∈ f.support, single (exponent u 0) (f.projected P.π c u 0)) +
      single 0 (b 0) - single (squareIndex f.s) 1 := by
  have e := half_recover P hP hi ((algebraMap K (RingOf K f.s 1)).comp (RingHom.id K))
    (fun j => projected f P (RingHom.id K) j + algebraMap K _ (b j)) (affineMon K f.s)
  have h₀ : coordinates f P (RingHom.id K) b 0 = affineMon K f.s 0 := e.1
  have h₁ : coordinates f P (RingHom.id K) b 1 =
      projected f P (RingHom.id K) 0 + algebraMap K _ (b 0) := e.2
  simp only [half,substitution,gapPoly,map_sub,map_mul,MvPolynomial.map_X,
    MvPolynomial.eval₂Hom_X',h₀,h₁,pow_two,affineMon,single_mul_single,one_mul]
  congr 2
  refine sum_congr rfl fun u _ => ?_
  change single (0 : Exponent f.s 1) (f.projected P.π c u 0) * single (exponent u 0) 1 = _
  rw [single_mul_single,zero_add,mul_one]

include hP hi in
theorem half_coeff (b : Fin 1 → K) (x : Exponent f.s 1) :
    (half f P b).coeff x =
      ((∑ u ∈ f.support, if exponent u 0 = x then f.projected P.π c u 0 else 0) +
        (if (0 : Exponent f.s 1) = x then b 0 else 0)) - (if squareIndex f.s = x then 1 else 0) := by
  simp only [half_eq f P hP hi,coeff_sub,coeff_sum,coeff_single,coeff_add,Finsupp.add_apply,
    Finsupp.sub_apply,Finsupp.finsetSum_apply,Finsupp.single_apply]

include hP hi in
theorem half_square (b : Fin 1 → K) : squareIndex f.s ∈ (half f P b).coeff.support := by
  have h : (0 : Exponent f.s 1) ≠ squareIndex f.s := squareIndex_ne 0
  rw [Finsupp.mem_support_iff,half_coeff f P hP hi]
  simp [squareIndex_ne,h]

include hP hi in
theorem half_mem (b : Fin 1 → K) (x : Exponent f.s 1) (hx : x ∈ (half f P b).coeff.support) :
    x = 0 ∨ x = squareIndex f.s ∨ ∃ u : Fin f.s → ℤ, x = exponent u 0 ∧ IsIntegral ℤ (f.value u) := by
  by_contra! h
  rw [Finsupp.mem_support_iff,half_coeff f P hP hi] at hx
  apply hx
  rw [ite_eq_right (Ne.symm h.1),ite_eq_right (Ne.symm h.2.1),sub_zero,add_zero]
  refine sum_eq_zero fun u _ => ?_
  split
  next e =>
    have h₀ : f.projected P.π c u = 0 := by
      by_contra hh
      apply h.2.2 u e.symm
      unfold LocalFrame.projected at hh
      split at hh
      next hg => exact f.projected_integral P.π P.kernel hg.choose_spec hh
      next => exact (hh rfl).elim
    rw [h₀]
    rfl
  rfl

include hP hi in
theorem theta_half (b : Fin 1 → K) (S : Finset (FinitePlace K)) (v : ↥S) :
    theta f P (S := S) (.inr v) (half f P b) = 0 := by
  let V : Moving.Place S := .inr v
  have hs := half_square f P hP hi b
  have hg : half f P b ≠ 0 := by intro h; rw [h] at hs; simp at hs
  obtain ⟨u,hu,e⟩ := theta_leads f P hg V
  rw [finite_transform] at hu
  have hz : omega f 1 V (squareIndex f.s) = 0 := map_zero (lambda f V)
  rw [e]
  refine le_antisymm ?_ (hz.symm.trans_le (hu.weight _ hs))
  rcases half_mem f P hP hi b u hu.1 with rfl|rfl|⟨w,rfl,hw⟩
  · exact le_of_eq (map_zero _)
  · exact le_of_eq hz
  change 1 * Real.log (v.val.val (f.value w)) / (Module.finrank ℚ K : ℝ) ≤ 0
  rw [one_mul]
  exact div_nonpos_of_nonpos_of_nonneg
    (Real.log_nonpos (v.val.val.nonneg _) (finite_integral_le hw v.val)) (Nat.cast_nonneg _)

end RPH.SimplePrime.Gap
