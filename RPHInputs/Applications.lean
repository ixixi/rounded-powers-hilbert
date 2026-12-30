module

public import RPH

@[expose] public section


/-! Specializations of the existing arguments for the hypotheses in the text. -/
noncomputable section
open NumberField Filter RPH.Moving RPH.Projection RPH.Laurent RPH.Parameters
open RPH.GenericGerms RPH.GenericLaurent RPH.GenericIndependence RPH.GenericTranslation
open RPH.GenericBox RPH.GenericBounds RPH.Weighted RPH.Series
open scoped Topology Classical
namespace RPH.Final

variable {k p l c J : ℕ} {K E : Type} [Field K] [NumberField K] [Field E]
  {a : ℕ → Fin k → ℝ} {X : ℝ} {A : Fin J → Fin k → ℝ}

/-- Finite generation supplies the countability argument used in Sections 4 and 10. -/
theorem countable_parameters {ρ : K →+* E} (h : FiniteParameters ρ) : Countable E := by
  let _ := ρ.toAlgebra
  let _ : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  obtain ⟨S,hS⟩ := h
  have ht := RegularConstants.countable_coeff (K := K) S
  rw [hS] at ht
  exact Function.Injective.countable (f := fun x : E => (⟨x, by simp⟩ : (⊤ : IntermediateField K E)))
    (fun _ _ he => congrArg Subtype.val he)

section Parameters
variable (f : LocalFrame a K) (P : Split (f.W c) p l)
  (z : ℕ → Fin k → ℤ) {m : ℕ → ℕ} (hm : StrictMono m)
  (he : Sublinear (fun n => f.M*m n+c)
    (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))))
  (ρ : K →+* E) (hρ : FiniteParameters ρ) (φ : E →+* Sequences K)
  (hφ : ∀ x, φ (ρ x) = emit K (fun _ => x)) (hs : SmallMap m φ)
include hm he hρ hφ hs

/-- Lemma 4.2, with the fixed subspace theorem applied. -/
theorem generic_nonzero (F : Index f.s l →₀ E) (hF : F ≠ 0)
    (y : Index f.s l → ℕ → K) (hy : ∀ i ∈ F.support, φ (F i) = emit K (y i)) :
    ∀ᶠ n in atTop, ∑ i ∈ F.support, y i n * mon (atT f (m n)) (atZ f P z (m n)) i ≠ 0 := by
  let _ := ρ.toAlgebra
  let _ : Countable E := countable_parameters hρ
  let _ : CharZero E := charZero_of_injective_ringHom ρ.injective
  exact Genericity.nonzero f (Specialization.fixed K) φ hφ P z hm he hs F hF y hy

/-- Corollary 4.4 for the finitely generated parameter field. -/
theorem local_growth {S : Finset (FinitePlace K)} (hpos : 0 < f.s)
    (had : Weighted.Admissible f S) (v : Moving.Place S) (F : RingOf E f.s l) (hF : F ≠ 0)
    (y : ℕ → K) (hy : emit K y = observe f φ P z m F) :
    letI := ρ.toAlgebra
    (∀ᶠ n in atTop, y n ≠ 0) ∧
    Tendsto (fun n => localLog v (y n) / (m n : ℝ)) atTop (𝓝 (theta f P v F)) := by
  let _ := ρ.toAlgebra
  let _ : Countable E := countable_parameters hρ
  exact SimplePrime.local_growth f P φ z hφ hm he hs hpos had v F hF y hy

end Parameters

/-- Lemma 10.1, with the row condition derived from the passing residue. -/
theorem reduced (D : Coeff.Data X A K) (hc : D.frame.GoodAt c)
    (P : Split (D.frame.W c) p l) (ρ : K →+* E) (hρ : FiniteParameters ρ)
    (b : Fin p → E) (G : Params k E) (hG : Squarefree G) :
    GenericBack.substitution D.frame P ρ b G ≠ 0 ∧
    Squarefree (GenericBack.substitution D.frame P ρ b G) := by
  let _ : Countable E := countable_parameters hρ
  have h := SimplePrime.substitution_squarefree D.frame P ρ b (D.robust c hc P) hG
  exact ⟨h.ne_zero,h⟩

end RPH.Final
