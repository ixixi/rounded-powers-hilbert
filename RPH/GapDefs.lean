module

public import RPH.RealThreshold
public import RPH.GenericLaurent

@[expose] public section


/-! The trace polynomial for the gap and its characters. -/
noncomputable section
open Polynomial RPH.Laurent
open scoped Classical
namespace RPH.SimplePrime.Gap

variable {K : Type} [Field K] [NumberField K] {s : ℕ}

abbrev Roots (x : K) := ↥((minpoly ℚ x).rootSet K)

def tr (x : K) (n : ℕ) : ℤ :=
  if h : ∃ z : ℤ, (z : K) = ∑ i : Roots x, i.val ^ n then h.choose else 0

def b (β : ℝ) (x : K) (n : ℕ) : ℤ := ⌊β ^ n⌋ - tr x n

def monomial (x : K) (w : Roots x → Fin s → ℤ) (c : ℕ) (i : Roots x) : RingOf K s 0 :=
  AddMonoidAlgebra.single (exponent (w i) 0) (i.val ^ c)

def H (x : K) (w : Roots x → Fin s → ℤ) (c : ℕ) (b₁ b₂ : ℤ) : RingOf K s 0 :=
  (∑ i, monomial x w c i ^ 2) + b₂ - ((∑ i, monomial x w c i) + b₁) ^ 2

end RPH.SimplePrime.Gap
