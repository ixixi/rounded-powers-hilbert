module

public import RPH.Limits
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Order.Filter.Germ.Basic

@[expose] public section


/-! A parameter field acts by germs of evaluations, not by maps into the
ground field at individual times. -/
noncomputable section
open Filter
namespace RPH.Parameters
variable {K ι : Type} [Field K] (x : ℕ → ι → K)
abbrev Sequences (K : Type) := Germ (atTop : Filter ℕ) K

def equations : Ideal (MvPolynomial ι K) :=
  ⨅ n, RingHom.ker (MvPolynomial.eval (x n))

theorem vanishes {P : MvPolynomial ι K} :
    P ∈ equations x ↔ ∀ n, MvPolynomial.eval (x n) P = 0 := by
  simp [equations,RingHom.mem_ker]

def Generic : Prop :=
  ∀ P : MvPolynomial ι K, P ∉ equations x →
    ∀ᶠ n in atTop, MvPolynomial.eval (x n) P ≠ 0

theorem minimal_closure [Finite ι] :
    ∃ m : ℕ → ℕ, StrictMono m ∧ Generic (x ∘ m) := by
  let S : Set (Ideal (MvPolynomial ι K)) :=
    {I | ∃ m : ℕ → ℕ, StrictMono m ∧ I = equations (x ∘ m)}
  obtain ⟨I,⟨m,hm,rfl⟩,hmax⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian (MvPolynomial ι K) (MvPolynomial ι K)) S
    ⟨_,id,strictMono_id,rfl⟩
  refine ⟨m,hm,?_⟩
  intro P hp
  by_contra he
  have hf : ∃ᶠ n in atTop, MvPolynomial.eval ((x ∘ m) n) P = 0 := he
  obtain ⟨r,hr,h⟩ := extraction_of_frequently_atTop hf
  apply hmax (equations (x ∘ (m ∘ r))) ⟨_,hm.comp hr,rfl⟩
  refine lt_of_le_not_ge ?_ (fun hle => hp (hle ((vanishes _).mpr h)))
  exact fun Q hQ => (vanishes _).mpr (fun j => (vanishes _).mp hQ (r j))

theorem prime (h : Generic x) : (equations x).IsPrime := by
  constructor
  · apply (Ideal.ne_top_iff_one _).mpr
    intro he
    simpa using (vanishes _).mp he 0
  · intro P Q hpq
    by_contra! hn
    obtain ⟨n,hp,hq⟩ := ((h P hn.1).and (h Q hn.2)).exists
    have he := (vanishes _).mp hpq n
    rw [map_mul] at he
    exact mul_ne_zero hp hq he

def ev : MvPolynomial ι K →+* Sequences K where
  toFun P := ↑(fun n => MvPolynomial.eval (x n) P)
  map_one' := by simp only [map_one]; rfl
  map_zero' := by simp only [map_zero]; rfl
  map_mul' P Q := by simp only [map_mul];rfl
  map_add' P Q := by simp only [map_add];rfl

def evQuot : (MvPolynomial ι K ⧸ equations x) →+* Sequences K :=
  Ideal.Quotient.lift _ (ev x) (fun P hp => by
    change (↑(fun n => MvPolynomial.eval (x n) P) : Sequences K) = ↑(0 : ℕ → K)
    exact Germ.coe_eq.mpr (Eventually.of_forall ((vanishes _).mp hp)))

theorem ev_unit (h : Generic x) (P : MvPolynomial ι K) (hp : P ∉ equations x) :
    IsUnit (ev x P) := by
  let y := fun n => MvPolynomial.eval (x n) P
  refine isUnit_iff_exists_inv.mpr ⟨↑(y⁻¹),?_⟩
  change (↑(y * y⁻¹) : Sequences K) = ↑(1 : ℕ → K)
  exact Germ.coe_eq.mpr ((h P hp).mono (fun n hn => mul_inv_cancel₀ hn))

theorem generic_field (h : Generic x) :
    let _ := prime x h
    ∃ φ : FractionRing (MvPolynomial ι K ⧸ equations x) →+* Sequences K,
      ∀ P : MvPolynomial ι K, φ (algebraMap _ _ (Ideal.Quotient.mk (equations x) P)) = ev x P := by
  intro hp
  let A := MvPolynomial ι K ⧸ equations x
  have hu (y : ↥(nonZeroDivisors A)) : IsUnit (evQuot x y.val) := by
    have hn : y.val ≠ 0 := nonZeroDivisors.ne_zero y.property
    obtain ⟨P,hP⟩ := Ideal.Quotient.mk_surjective (I := equations x) y.val
    rw [← hP] at hn ⊢
    exact ev_unit x h P (mt Ideal.Quotient.eq_zero_iff_mem.mpr hn)
  exact ⟨IsLocalization.lift hu,fun _ => (IsLocalization.lift_eq hu _).trans
    (Ideal.Quotient.lift_mk _ _ _)⟩


open Height

theorem log_nonneg [NumberField K] (r : K) : 0 ≤ logHeight₁ r :=
  Real.log_nonneg (one_le_mulHeight₁ _)

theorem polynomial_height [NumberField K] {m : ℕ → ℕ} (hm : StrictMono m)
    (hx : ∀ i, Sublinear m (fun n => logHeight₁ (x n i)))
    (P : MvPolynomial ι K) :
    Sublinear m (fun n => logHeight₁ (MvPolynomial.eval (x n) P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using (sublinear_const hm (logHeight₁ a))
  | add P Q hp hq =>
    simp only [map_add]
    exact (((sublinear_const hm (totalWeight K * Real.log 2)).add hp).add hq).mono
      (fun _ => log_nonneg _) (fun _ => logHeight₁_add_le _ _)
  | mul_X P i hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact (hp.add (hx i)).mono (fun _ => log_nonneg _) (fun _ => logHeight₁_mul_le _ _)

theorem fraction_height [NumberField K] {m : ℕ → ℕ} (hm : StrictMono m)
    (hx : ∀ i, Sublinear m (fun n => logHeight₁ (x n i))) (P Q : MvPolynomial ι K) :
    Sublinear m (fun n => logHeight₁ (MvPolynomial.eval (x n) P / MvPolynomial.eval (x n) Q)) := by
  refine ((polynomial_height x hm hx P).add (polynomial_height x hm hx Q)).mono
    (fun _ => log_nonneg _) ?_
  intro n
  rw [div_eq_mul_inv]
  simpa only [logHeight₁_inv] using logHeight₁_mul_le
    (MvPolynomial.eval (x n) P) (MvPolynomial.eval (x n) Q)⁻¹

/-- Each nonzero parameter function has its own eventually nonzero small
representative. No common time of definition for the field is assumed. -/
theorem small_field [NumberField K] {m : ℕ → ℕ} (hm : StrictMono m)
    (hx : ∀ i, Sublinear m (fun n => logHeight₁ (x n i))) (h : Generic x) :
    let _ := prime x h
    ∃ φ : FractionRing (MvPolynomial ι K ⧸ equations x) →+* Sequences K,
      (∀ P : MvPolynomial ι K, φ (algebraMap _ _ (Ideal.Quotient.mk (equations x) P)) = ev x P) ∧
      ∀ a, a ≠ 0 → ∃ y : ℕ → K, φ a = ↑y ∧ (∀ᶠ n in atTop, y n ≠ 0) ∧
        Sublinear m (fun n => logHeight₁ (y n)) := by
  intro hp
  obtain ⟨φ,hφ⟩ := generic_field x h
  refine ⟨φ,hφ,?_⟩
  intro a ha
  let A := MvPolynomial ι K ⧸ equations x
  obtain ⟨p,q,hq,he⟩ := IsFractionRing.div_surjective A a
  have hn := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := FractionRing A) hq
  obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective (I := equations x) p
  obtain ⟨Q,rfl⟩ := Ideal.Quotient.mk_surjective (I := equations x) q
  have hQ : Q ∉ equations x := fun he =>
    hn (by rw [Ideal.Quotient.eq_zero_iff_mem.mpr he,map_zero])
  have hP : P ∉ equations x := by
    intro hP'
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hP',map_zero,zero_div] at he
    exact ha he.symm
  refine ⟨fun n => MvPolynomial.eval (x n) P / MvPolynomial.eval (x n) Q,
    ?_, (Eventually.and (h P hP) (h Q hQ)).mono
      (fun _ hh => div_ne_zero hh.1 hh.2),fraction_height x hm hx P Q⟩
  have he' := congrArg φ (div_eq_iff hn |>.mp he)
  rw [map_mul,hφ,hφ] at he'
  apply (ev_unit x h Q hQ).mul_left_inj.mp
  rw [← he']
  exact Germ.coe_eq.mpr ((h Q hQ).mono (fun _ hn' => (div_mul_cancel₀ _ hn').symm))

theorem small_parameters [Finite ι] [NumberField K] {m : ℕ → ℕ} (hm : StrictMono m)
    (hx : ∀ i, Sublinear m (fun n => logHeight₁ (x n i))) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ h : Generic (x ∘ r),
      let _ := prime (x ∘ r) h
      ∃ φ : FractionRing (MvPolynomial ι K ⧸ equations (x ∘ r)) →+* Sequences K,
        (∀ P : MvPolynomial ι K,
          φ (algebraMap _ _ (Ideal.Quotient.mk (equations (x ∘ r)) P)) = ev (x ∘ r) P) ∧
        ∀ a, a ≠ 0 → ∃ y : ℕ → K, φ a = ↑y ∧ (∀ᶠ n in atTop, y n ≠ 0) ∧
          Sublinear (m ∘ r) (fun n => logHeight₁ (y n)) := by
  obtain ⟨r,hr,h⟩ := minimal_closure x
  exact ⟨r,hr,h, small_field (x ∘ r) (hm.comp hr) (fun i => (hx i).restrict hr) h⟩
end RPH.Parameters
