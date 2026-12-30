module

public import RPH.ParameterRationalField

@[expose] public section


/-! A quotient of functions over K taking rational values at the
parameter germs comes from the rational function field of the closure.
One nonvanishing rational coordinate of its denominator suffices. -/
noncomputable section
open Filter Module MvPolynomial RPH.Parameters RPH.GenericGerms RPH.Series
open scoped Classical
namespace RPH.ParameterRational

variable {K I ι : Type} [Field K] [CharZero K] {x : ℕ → ι → ℚ}

theorem relation (b : Basis I ℚ K) (i : I) (P Q : MvPolynomial ι K) (y : ℕ → ℚ)
    (he : ev (rows K x) P = point (algebraMap ℚ K) (emit ℚ y) * ev (rows K x) Q) :
    ev x (component b i P) = emit ℚ y * ev x (component b i Q) := by
  have hh : ∀ᶠ n in atTop, eval (rows K x n) P =
      algebraMap ℚ K (y n) * eval (rows K x n) Q := Germ.coe_eq.mp he
  apply Germ.coe_eq.mpr
  filter_upwards [hh] with n hn
  change eval (x n) (component b i P) = y n * eval (x n) (component b i Q)
  rw [component_eval,component_eval,← smul_eq_mul,← map_smul,Algebra.smul_def]
  exact congrArg (b.coord i) hn

variable [(equations x).IsPrime] [(equations (rows K x)).IsPrime]
    {ψ : Func x →+* Sequences ℚ} {φ : Func (rows K x) →+* Sequences K}

theorem commutes (hψ : Evaluates x ψ) (hφ : Evaluates (rows K x) φ) (z : Func x) :
    φ (embed K x z) = point (algebraMap ℚ K) (ψ z) := by
  have hp (P) : φ (embed K x (q x P)) = point (algebraMap ℚ K) (ψ (q x P)) := by
    rw [embed_q,hφ,hψ]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun n =>
      (map_eval (algebraMap ℚ K) (x n) P).symm)
  obtain ⟨P,Q,hQ,he⟩ := fraction x z
  have hu := ((isUnit_iff_ne_zero.mpr hQ).map ψ).map (point (algebraMap ℚ K))
  apply hu.mul_left_inj.mp
  calc
    _ = φ (embed K x (z * q x Q)) := by rw [← hp,map_mul,map_mul]
    _ = φ (embed K x (q x P)) := by rw [← (div_eq_iff hQ).mp he]
    _ = _ := by rw [hp,(div_eq_iff hQ).mp he,map_mul,map_mul]

theorem descended_eq (hψ : Evaluates x ψ) (hφ : Evaluates (rows K x) φ) :
    (embed K x).fieldRange = descended (algebraMap ℚ K) φ := by
  ext z
  rw [RingHom.mem_fieldRange]
  change (∃ a, embed K x a = z) ↔ φ z ∈ (point (algebraMap ℚ K)).range
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨ψ a,(commutes hψ hφ a).symm⟩
  rintro ⟨v,hv⟩
  obtain ⟨G,hG⟩ := lift_exists ℚ
  let y := G v
  have hy : point (algebraMap ℚ K) (emit ℚ y) = φ z := (congrArg _ (hG v)).trans hv
  obtain ⟨P,Q,hQ,he⟩ := fraction (rows K x) z
  have hh : ev (rows K x) P = point (algebraMap ℚ K) (emit ℚ y) * ev (rows K x) Q := by
    rw [hy,← hφ,← hφ,(div_eq_iff hQ).mp he,map_mul]
  let b := Module.Free.chooseBasis ℚ K
  obtain ⟨i,hi⟩ := not_forall.mp (mt (equations_iff b x Q).mpr
    (mt (q_zero_iff _ Q).mpr hQ))
  have hn : q x (component b i Q) ≠ 0 := mt (q_zero_iff _ _).mp hi
  let a := q x (component b i P) / q x (component b i Q)
  have ha : ψ a = emit ℚ y := by
    apply ((isUnit_iff_ne_zero.mpr hn).map ψ).mul_left_inj.mp
    rw [← map_mul,show a * q x (component b i Q) = q x (component b i P)
      from div_mul_cancel₀ _ hn,hψ,hψ]
    exact relation b i P Q y hh
  exact ⟨a,φ.injective (by rw [commutes hψ hφ,ha,hy])⟩

end RPH.ParameterRational
