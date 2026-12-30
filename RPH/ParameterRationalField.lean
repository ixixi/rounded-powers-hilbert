module

public import RPH.ParameterRationalComponents

@[expose] public section


/-! Extension of constants on the coordinate rings of the closures
and on their fields of fractions. -/
noncomputable section
open Filter Module MvPolynomial RPH.Parameters RPH.GenericGerms
open scoped Classical
namespace RPH.ParameterRational

variable {F K ι : Type} [Field F] [Field K] [CharZero K]

abbrev Coord (x : ℕ → ι → F) := MvPolynomial ι F ⧸ equations x
abbrev Func (x : ℕ → ι → F) := FractionRing (Coord x)

def q (x : ℕ → ι → F) : MvPolynomial ι F →+* Func x :=
  (algebraMap (Coord x) _).comp (Ideal.Quotient.mk (equations x))

def const (x : ℕ → ι → F) : F →+* Func x :=
  (q x).comp C

def Evaluates (x : ℕ → ι → F) (φ : Func x →+* Sequences F) : Prop :=
  ∀ P, φ (q x P) = ev x P

theorem evaluations (x : ℕ → ι → F) (hx : Generic x) :
    ∃ φ : Func x →+* Sequences F, Evaluates x φ := generic_field x hx

theorem const_eval (x : ℕ → ι → F) {φ : Func x →+* Sequences F}
    (h : Evaluates x φ) (a : F) : φ (const x a) = emit F (fun _ => a) := by
  rw [const,RingHom.comp_apply,h]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => eval_C _)

theorem variable_eval (x : ℕ → ι → F) {φ : Func x →+* Sequences F}
    (h : Evaluates x φ) (i : ι) : φ (q x (X i)) = emit F (fun n => x n i) := by
  rw [h]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => eval_X _)

theorem q_zero_iff (x : ℕ → ι → F) [(equations x).IsPrime] (P : MvPolynomial ι F) :
    q x P = 0 ↔ P ∈ equations x := by
  rw [q,RingHom.comp_apply,← map_zero (algebraMap (Coord x) (Func x)),
    (IsFractionRing.injective _ _).eq_iff,Ideal.Quotient.eq_zero_iff_mem]

theorem fraction (x : ℕ → ι → F) [(equations x).IsPrime] (z : Func x) :
    ∃ P Q, q x Q ≠ 0 ∧ q x P / q x Q = z := by
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective (Coord x) z
  obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective (I := equations x) a
  obtain ⟨Q,rfl⟩ := Ideal.Quotient.mk_surjective (I := equations x) b
  have hn := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := Func x) hb
  exact ⟨P,Q,hn,e⟩

variable (K) (x : ℕ → ι → ℚ)

theorem map_mem (P : MvPolynomial ι ℚ) :
    MvPolynomial.map (algebraMap ℚ K) P ∈ equations (rows K x) ↔ P ∈ equations x := by
  rw [vanishes,vanishes]
  apply forall_congr'
  intro n
  rw [rows,← map_eval, map_eq_zero_iff _ (algebraMap ℚ K).injective]

def coordMap : Coord x →+* Coord (rows K x) :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (MvPolynomial.map (algebraMap ℚ K)))
    (fun P hp => Ideal.Quotient.eq_zero_iff_mem.mpr ((map_mem K x P).mpr hp))

theorem coordMap_injective : Function.Injective (coordMap K x) := by
  rw [RingHom.injective_iff_ker_eq_bot]
  apply bot_unique
  intro a ha
  obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective (I := equations x) a
  have he : Ideal.Quotient.mk (equations (rows K x)) (MvPolynomial.map (algebraMap ℚ K) P) = 0 :=
    RingHom.mem_ker.mp ha
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((map_mem K x P).mp
    (Ideal.Quotient.eq_zero_iff_mem.mp he))

variable [(equations x).IsPrime] [(equations (rows K x)).IsPrime]

def embed : Func x →+* Func (rows K x) :=
  IsFractionRing.lift (g := (algebraMap (Coord (rows K x)) _).comp (coordMap K x))
    ((IsFractionRing.injective _ _).comp (coordMap_injective K x))

theorem embed_q (P : MvPolynomial ι ℚ) :
    embed K x (q x P) = q (rows K x) (MvPolynomial.map (algebraMap ℚ K) P) := by
  unfold embed q
  rw [RingHom.comp_apply,IsFractionRing.lift_algebraMap]
  rfl

theorem embed_var (i : ι) :
    embed K x (q x (X i)) = q (rows K x) (X i) := by
  rw [embed_q,map_X]

end RPH.ParameterRational
