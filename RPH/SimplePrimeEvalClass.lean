module

public import RPH.SimplePrimeEvalPrepare
public import RPH.SimplePrimeSubstitution
public import RPH.SimplePrimeFixed

@[expose] public section


/-! The three prime asymptotics for moving polynomials. The same residue
class and the actual observation times are retained throughout selection. -/
noncomputable section
open Filter NumberField RPH.Projection RPH.Parameters RPH.GenericBack
open scoped Classical
namespace RPH.SimplePrime

theorem eventually_refined {P : ℕ → Prop}
    (h : ∀ m : ℕ → ℕ, StrictMono m → ∃ r : ℕ → ℕ, ∀ᶠ n in atTop, P (m (r n))) :
    ∀ᶠ n in atTop, P n := by
  by_contra he
  have hf : ∃ᶠ n in atTop, ¬ P n := fun hp => he (hp.mono fun _ h => not_not.mp h)
  obtain ⟨m,hm,hh⟩ := extraction_of_frequently_atTop hf
  obtain ⟨r,hr⟩ := h m hm
  obtain ⟨n,hn⟩ := hr.exists
  exact hh (r n) hn

theorem sublinear_refined {u : ℕ → ℝ}
    (h : ∀ m : ℕ → ℕ, StrictMono m → ∃ r : ℕ → ℕ,
      Sublinear (m ∘ r) (fun n => u (m (r n)))) : Sublinear id u := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  apply eventually_refined
  intro m hm
  obtain ⟨r,hr⟩ := h m hm
  exact ⟨r,Metric.tendsto_nhds.mp hr ε hε⟩

theorem refine_values (b : ℕ → ℤ) (cost : ℕ → ℝ)
    (h : ∀ m : ℕ → ℕ, StrictMono m → ∃ r : ℕ → ℕ,
      (∀ᶠ n in atTop, b (m (r n)) ≠ 0) ∧
      Sublinear (m ∘ r) (fun n => logR1 (b (m (r n))) - cost (m (r n))) ∧
      Sublinear (m ∘ r) (fun n => logsf (b (m (r n))) - cost (m (r n))) ∧
      Sublinear (m ∘ r) (fun n => lograd (b (m (r n))) - cost (m (r n)))) :
    (∀ᶠ n in atTop, b n ≠ 0) ∧
    Sublinear id (fun n => logR1 (b n) - cost n) ∧
    Sublinear id (fun n => logsf (b n) - cost n) ∧
    Sublinear id (fun n => lograd (b n) - cost n) := by
  choose r hr using h
  exact ⟨eventually_refined (fun m hm => ⟨_,(hr m hm).1⟩),
    sublinear_refined (fun m hm => ⟨_,(hr m hm).2.1⟩),
    sublinear_refined (fun m hm => ⟨_,(hr m hm).2.2.1⟩),
    sublinear_refined (fun m hm => ⟨_,(hr m hm).2.2.2⟩)⟩

variable {k p l c D : ℕ} {a : ℕ → Fin k → ℝ} {K : Type} [Field K] [NumberField K]
  {f : LocalFrame a K}

theorem PrimeBound.eval_class (H : PrimeBound f) (hpos : 0 < f.s) (hc : c < f.M)
    (P : Split (f.W c) p l) (hr : RowsRobust f P) (z : ℕ → Fin k → ℤ)
    (he : Sublinear id (fun n => logErrorAt a n (z n)))
    (G : ℕ → MvPolynomial (Fin k) ℤ) (hd : ∀ n, (G n).totalDegree ≤ D)
    (hsq : ∀ n, Squarefree (MvPolynomial.map (algebraMap ℤ K) (G n)))
    (hx : ∀ i, Sublinear id (fun n => Real.log (max |((G n).coeff i : ℝ)| 1)))
    (T : Finset ℕ) (ht : Weighted.Admissible f (above K T)) :
    let b n := MvPolynomial.eval (z (f.M*n+c)) (G (f.M*n+c))
    (∀ᶠ n in atTop, b n ≠ 0) ∧
    Sublinear id (fun n => logR1 (b n) - untruncated T (b n)) ∧
    Sublinear id (fun n => logsf (b n) - untruncated T (b n)) ∧
    Sublinear id (fun n => lograd (b n) - untruncated T (b n)) := by
  intro b
  apply refine_values b (fun n => untruncated T (b n))
  intro m hm
  obtain ⟨r,hr',E,hE,hE',ρ,φ,hgen,hφ,hs,t,F,hF,ho⟩ :=
    prepare_family f P z G he hd hsq hx hm
  let _ := ρ.toAlgebra
  have hsq' := substitution_squarefree f P ρ t hr hF
  have htime : StrictMono (fun n => f.M*(m ∘ r) n+c) :=
    fun _ _ h => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (hm (hr' h)) f.pos) _
  exact ⟨r,H.eval_away hpos hc P z (hm.comp hr') (he.restrict htime)
    φ hgen hφ hs _ hsq'.ne_zero hsq' (fun n => b (m (r n))) ho T (theta_off P _ T ht)⟩

end RPH.SimplePrime
