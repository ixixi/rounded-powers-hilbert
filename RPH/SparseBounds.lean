module

public import RPH.SparseFaces

@[expose] public section


/-! Bounds for the coefficients of a logarithmic primitive and its chosen column. -/
noncomputable section
open scoped Classical
open RPH.Laurent AddMonoidAlgebra Finset
namespace RPH.Sparse
variable {s d J N : ℕ} {w : Exponent s 0 →+ ℤ} {h : R s} {q : Fin d → R s} {n : ℤ}

def Bounds (D : Fin d → Fin s → R s) (C : Fin d → R s) (w : Exponent s 0 →+ ℤ) :=
  ∀ {h q}, System D h q → ∀ n, Bdd w n h →
    (∀ j, Bdd w n (q j)) ∧ Bdd w n (∑ j, q j * C j)

theorem bounds_standard {A B : Fin J → Fin s → Vec d} {a : Fin s}
    (ho : Omitting (V standard N A B) a) (hw : ∀ i, i ≠ a → Along w (standard i) 0) :
    Bounds (grad ∘ splitRows standard N A B) (V standard N A B a) w := by
  intro h q H n hh
  have he (i : Fin s) : Bdd w n (∑ j, q j * V standard N A B i j) := by
    simpa only [H i,Function.comp_apply,grad_standard] using hh.deriv i
  refine ⟨?_,he a⟩
  let M (i : {i // i ≠ a}) := V standard N A B i.val
  apply bdd_columns w n M 0 _ _ _ q
  · intro i
    simpa only [Pi.zero_apply,sub_zero,M] using he i.val
  · exact fun i j => neutral_support (hw i.val i.property) j
  · exact fun _ _ => Bdd.zero _ _
  · exact fun L hL => ho L fun i hi => hL ⟨i,hi⟩

def logD (i : Fin s ⊕ Unit) (h : R s) : R s :=
  Sum.elim (fun i => euler i h) (fun _ => 0) i

theorem Bdd.logD (hb : Bdd w n h) (i : Fin s ⊕ Unit) :
    Bdd w n (Sparse.logD i h) := by
  cases i with
  | inl i => exact hb.deriv i
  | inr _ => exact Bdd.zero _ _

variable {A : Fin J → (Fin s ⊕ Unit) → Vec d}

theorem logD_fixed (H : System (grad ∘ splitRows fixedShape N A 0) h q) (i : Fin s ⊕ Unit) :
    logD i h = (∑ j, q j * V fixedShape N A 0 i j) -
      (∑ j, q j * V fixedShape N A 0 (.inr ()) j) := by
  cases i with
  | inl i =>
    simpa only [logD,Sum.elim_inl,Function.comp_apply,grad_fixed,mul_sub,sum_sub_distrib] using H i
  | inr i => rw [sub_self]; rfl

theorem logD_diff (H : System (grad ∘ splitRows fixedShape N A 0) h q) (i b : Fin s ⊕ Unit) :
    logD i h - logD b h =
      ∑ j, q j * (V fixedShape N A 0 i j - V fixedShape N A 0 b j) := by
  rw [logD_fixed H i,logD_fixed H b]
  simp only [mul_sub,sum_sub_distrib,sub_sub_sub_cancel_right]

theorem bounds_fixed (hn : 0 < N) {a b : Fin s ⊕ Unit}
    (ho : OmittingTwo (V fixedShape N A 0) a b) (hb : b ≠ a) :
    Bounds (grad ∘ splitRows fixedShape N A 0) (V fixedShape N A 0 a)
      (coordWeight a - coordWeight b) := by
  intro h q H n hh
  let w := coordWeight a - coordWeight b
  let M (i : {i // i ≠ a ∧ i ≠ b}) := V fixedShape N A 0 i.val
  let E := V fixedShape N A 0 b
  have he : ∀ j, Bdd w (-1) (E j) := by
    intro j
    exact negative hn (by simpa [hb] using along_difference a b b) j
  have hd (i : Fin s ⊕ Unit) :
      Bdd w n (∑ j, q j * (V fixedShape N A 0 i j - E j)) := by
    rw [← logD_diff H i b]
    exact (hh.logD i).sub (hh.logD b)
  have hq : ∀ j, Bdd w n (q j) := by
    apply bdd_columns w n M (fun _ => E) _ (fun _ => he) _ q (fun i => hd i.val)
    · intro i j
      have hu : Along w (fixedShape i.val) 0 := by
        simpa [i.property.1,i.property.2] using along_difference a b i.val
      exact neutral_support hu j
    · exact fun L hL => ho L fun i hi ha => hL ⟨i,hi,ha⟩
  refine ⟨hq,?_⟩
  have hc : Bdd w n (∑ j, q j * E j) := by
    apply Bdd.sum
    intro j _
    exact ((hq j).mul (he j)).mono_bound (by omega)
  simpa only [mul_sub,sum_sub_distrib,sub_add_cancel] using (hd a).add hc

end RPH.Sparse
