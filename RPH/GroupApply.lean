module

public import RPH.GroupStage
public import RPH.GroupEarlier
public import RPH.GroupInduction
public import RPH.GroupUnchanged

@[expose] public section


/-! The geometric proof for a finite family of shifted polynomials.
The other parameters may be retained as independent constants at
every degree, including degrees not yet considered. -/
noncomputable section
open Polynomial
open scoped Classical
namespace RPH.Joint
variable {I : Type} [Fintype I] {k n : ℕ}

theorem geometric_over_earlier (h : Geometric) (d : I → ℕ) (hd : ∀ i, 2 ≤ d i ∧ d i ≤ k)
    (c b : Coeff) (u : I → ℤ) (hc : ∀ i a, c (d i) a ≠ 0) (hu : Distinct d u)
    (r : ℕ) (hr : r ≤ k) (hocc : ∃ i, d i = r) :
    let P i := generic (factors d hd c b u i)
    Function.Surjective (blocks (fun i : {i // d i = r} =>
      (P i.val).map (algebraMap (Functions k ℚ) (earlier d P r)))) := by
  obtain ⟨f,hf,hg⟩ := degree_stage h d hd c b u hc hu r hr hocc
  exact over_earlier d _ r f hf hg

theorem geometric_isolated (h : Geometric) (d : I → ℕ) (hd : ∀ i, 2 ≤ d i ∧ d i ≤ k)
    (c b : Coeff) (u : I → ℤ) (hc : ∀ i a, c (d i) a ≠ 0) (hu : Distinct d u)
    (r : ℕ) (hr : r ≤ k) :
    Isolated d (fun i => generic (factors d hd c b u i)) r := by
  by_cases hocc : ∃ i, d i = r
  · obtain ⟨f,hf,hg⟩ := degree_stage h d hd c b u hc hu r hr hocc
    exact isolated_of_extension d _ r f hf hg
  exact fun _ => ⟨1,fun _ _ => rfl,fun i hi => (hocc ⟨i,hi⟩).elim⟩

theorem geometric_direct (h : Geometric) (d : I → ℕ) (hd : ∀ i, 2 ≤ d i ∧ d i ≤ k)
    (c b : Coeff) (u : I → ℤ) (hc : ∀ i a, c (d i) a ≠ 0) (hu : Distinct d u) :
    Direct d (fun i => generic (factors d hd c b u i)) := by
  have hp (i) : 0 < d i := lt_of_lt_of_le (by decide : 0 < 2) (hd i).1
  exact direct_of_isolated d _ hd (fun i => (generic_degree _).trans
    (factor_shape (hd i).2 (hp i) _ _).2) (fun i => sep_factor _ (hp i) _ _ (hc i))
      (geometric_isolated h d hd c b u hc hu)

theorem geometric_unchanged (h : Geometric) (d : I → ℕ) (hd : ∀ i, 2 ≤ d i ∧ d i ≤ n)
    (c b : Coeff) (u : I → ℤ) (hc : ∀ i a, c (d i) a ≠ 0) (hu : Distinct d u)
    (hn : n ≤ k) :
    SameAction (∏ i, generic (factors d hd c b u i))
      (∏ i, generic (factors d (fun j => ⟨(hd j).1,(hd j).2.trans hn⟩) c b u i)) := by
  let hd' (i) : 2 ≤ d i ∧ d i ≤ k := ⟨(hd i).1,(hd i).2.trans hn⟩
  let P i := generic (factors d hd c b u i)
  let Q i := generic (factors d hd' c b u i)
  have hs : Function.Surjective (blocks Q) := by
    intro v
    obtain ⟨σ,hσ⟩ := earlier_permutations d Q (geometric_isolated h d hd' c b u hc hu) v
    exact ⟨σ,funext fun i => hσ i (hd' i).2⟩
  obtain ⟨f,hf⟩ := add_parameters hn
  have he : (fun i => (P i).map f) = Q := funext fun i => hf _ (hd i).2 _ _
  have hp (i) : P i ≠ 0 := (sep_factor (hd i).2 (lt_of_lt_of_le (by decide : 0 < 2)
    (hd i).1) _ _ (hc i)).ne_zero
  have hh := unchanged_action P hp f
    (Eq.mpr (congrArg (fun q => Function.Surjective (blocks q)) he) hs)
  have hprod : (∏ i, P i).map f = ∏ i, Q i := by
    rw [Polynomial.map_prod]
    exact Finset.prod_congr rfl (fun i _ => congrFun he i)
  rw [hprod] at hh
  exact hh

end RPH.Joint
