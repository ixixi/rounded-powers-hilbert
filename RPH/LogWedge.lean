module

public import RPH.LogRows

@[expose] public section


/-! Local equation for div(ω) + D + π* A₀ + H, keeping the entire pullback
of infinity at each affine coordinate. -/
noncomputable section
namespace RPH.LogForm

abbrev Slots (α : Type) (s l : ℕ) := α ⊕ Fin s ⊕ Fin l

variable {K L α β : Type} [Field K] [Field L] [Algebra K L] {s l : ℕ}
    (δ : Slots α s l → Derivation K L L) (B : α → Slots α s l → L)
    (t : Fin s → L) (U : Fin l → L)

def topMatrix : Matrix (Slots α s l) (Slots α s l) L :=
  Matrix.of (Sum.elim B (Sum.elim (logRow δ ∘ t) (row δ ∘ U)))

variable [Fintype α] [DecidableEq α]

/-- A local equation for J in a cotangent frame. Here c is the coefficient
of the rational top form on the base in a local frame, a the equation
of the divisor clearing it, and D the reduced boundary equation. -/
def equation (c a D : L) : L := c * (topMatrix δ B t U).det * D * a

def factors (h : Fin l → L) : Slots α s l → L :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) h)

omit [DecidableEq α] in
theorem factors_prod (h : Fin l → L) :
    (∏ i : Slots α s l, factors h i) = ∏ j, h j := by
  simp [Slots,Fintype.prod_sum_type,factors]

variable (O : Subring L) [Fintype β] (d : β → L)

/-- Stalkwise effectivity, valid also where several boundary components
meet, without assuming the local equation for J itself is regular. -/
theorem effective (hδ : IntegralFrame O δ) (hB : ∀ i, Regular O (B i))
    (hd : ∀ b, d b ∈ O) (hn : ∀ b, d b ≠ 0) (ht : ∀ i, Monomial O d (t i))
    (h : Fin l → L) (hU : ∀ i, InfinityEquation O d (U i) (h i))
    {c a : L} (ha : c * a ∈ O) :
    equation δ B t U c a (∏ b, d b) * (∏ i, h i) ∈ O := by
  let A := topMatrix δ B t U
  let M := Matrix.of (fun i j => factors h i * A i j)
  have hm (i) : Logarithmic O (logRow δ ∘ d) (M i) := by
    change Logarithmic O _ (factors h i • A i)
    rcases i with i | i | i
    · change Logarithmic O _ ((1:L) • B i)
      rw [one_smul]
      exact .reg (hB i)
    · change Logarithmic O _ ((1:L) • logRow δ (t i))
      rw [one_smul]
      exact pullback_log O δ d hδ hn (ht i)
    exact pullback_affine O δ d hδ hn (hU i)
  have hh := logarithmic_det O d _ hd (clear_boundary O δ d hδ hn hd) M hm
  have he : M.det = (∏ i, h i) * A.det := by
    rw [← factors_prod (α := α) (s := s),← Matrix.det_mul_column]
  rw [he] at hh
  have h := O.mul_mem ha hh
  unfold equation
  convert h using 1
  ring

end RPH.LogForm
