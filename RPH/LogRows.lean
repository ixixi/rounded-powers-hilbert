module

public import RPH.LogDet
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section


/-! Pullback in a local trivialization of the cotangent bundle.
The boundary parameters need not be irreducible in the function field. -/
noncomputable section
namespace RPH.LogForm
variable {K L ι β : Type} [Field K] [Field L] [Algebra K L]
    (O : Subring L) (δ : ι → Derivation K L L)

def row (x : L) : ι → L := fun j => δ j x

def logRow (x : L) : ι → L := x⁻¹ • row δ x

def IntegralFrame : Prop := ∀ x ∈ O, Regular O (row δ x)

theorem log_mul {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    logRow δ (x*y) = logRow δ x + logRow δ y := by
  funext j
  simp only [logRow,row,Pi.smul_apply,Pi.add_apply,smul_eq_mul,Derivation.leibniz]
  field_simp
  ring

theorem log_zpow {x : L} (hx : x ≠ 0) (n : ℤ) :
    logRow δ (x^n) = (n:L) • logRow δ x := by
  funext j
  simp only [logRow,row,Pi.smul_apply,smul_eq_mul,Derivation.leibniz_zpow,zsmul_eq_mul,
    zpow_sub₀ hx,zpow_one]
  have hn : x ^ n ≠ 0 := zpow_ne_zero _ hx
  field_simp

/-- The extra equation at infinity is w itself, with its full
multiplicity. Once w is multiplied in, only a logarithmic row remains. -/
theorem infinity_row {x w : L} (hx : x = w⁻¹) :
    w • row δ x = (-1:L) • logRow δ w := by
  subst x
  funext j
  by_cases hw : w = 0
  · simp [hw,logRow,row]
  simp only [logRow,row,Pi.smul_apply,smul_eq_mul,Derivation.leibniz_inv]
  field_simp

variable [Fintype β] (d : β → L)

/-- Signed exponents accommodate both zeros and poles of torus coordinates. -/
def Monomial (x : L) : Prop :=
  ∃ u : L, u ≠ 0 ∧ u ∈ O ∧ u⁻¹ ∈ O ∧ ∃ e : β → ℤ, x = u * ∏ b, d b ^ e b

/-- The two affine charts of the target projective line. -/
def InfinityEquation (x h : L) : Prop :=
  (h = 1 ∧ x ∈ O) ∨ (x = h⁻¹ ∧ h ∈ O ∧ Monomial O d h)

variable (hδ : IntegralFrame O δ) (hn : ∀ b, d b ≠ 0)

include hδ hn in
theorem pullback_log {x : L} (hx : Monomial O d x) :
    Logarithmic O (logRow δ ∘ d) (logRow δ x) := by
  classical
  obtain ⟨u,hu,hu₁,hu₂,e,rfl⟩ := hx
  have he (S : Finset β) : (∏ b ∈ S, d b ^ e b) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun b _ => zpow_ne_zero _ (hn b))
  rw [log_mul δ hu (he _)]
  refine .add (.reg (fun j => O.mul_mem hu₂ (hδ _ hu₁ j))) ?_
  suffices aux : ∀ S : Finset β,
      Logarithmic O (logRow δ ∘ d) (logRow δ (∏ b ∈ S, d b ^ e b)) from aux .univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact .reg (by intro j; simp [row,logRow])
  | @insert b S hb ih =>
    rw [Finset.prod_insert hb,log_mul δ (zpow_ne_zero _ (hn b)) (he _),log_zpow δ (hn b)]
    exact .add (.scale (intCast_mem O _) (.pole b)) ih

include hδ hn in
theorem pullback_affine {x h : L} (hx : InfinityEquation O d x h) :
    Logarithmic O (logRow δ ∘ d) (h • row δ x) := by
  rcases hx with ⟨rfl,hx⟩ | ⟨hx,_,hh⟩
  · rw [one_smul]
    exact .reg (hδ x hx)
  rw [infinity_row δ hx]
  exact .scale (O.neg_mem O.one_mem) (pullback_log O δ d hδ hn hh)

include hδ hn in
omit [Fintype β] in
theorem clear_boundary (hd : ∀ b, d b ∈ O) (b : β) :
    Regular O (d b • (logRow δ ∘ d) b) := by
  rw [Function.comp_apply,logRow,smul_smul,mul_inv_cancel₀ (hn _),one_smul]
  exact hδ _ (hd b)

end RPH.LogForm
