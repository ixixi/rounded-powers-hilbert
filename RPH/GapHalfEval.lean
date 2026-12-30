module

public import RPH.GapHalf
public import RPH.SimplePrimeEvalClass
public import RPH.SimplePrimeTotal

@[expose] public section


/-! Evaluation on a chart with one free coordinate.  The finite list of
shifts allows a constant coefficient field on each further subsequence. -/
noncomputable section
open NumberField Filter RPH.Projection RPH.Series RPH.GenericGerms RPH.GenericLaurent
open RPH.GenericBack RPH.Survivors
open scoped Classical Topology
namespace RPH.SimplePrime.Gap

variable {K : Type} [Field K] [NumberField K] {c : ℕ} {a : ℕ → Fin 2 → ℝ}
    (f : LocalFrame a K) (P : Split (f.W c) 1 1) (z : ℕ → Fin 2 → ℤ)

theorem select_shift (hz : BoundedRoundingAt a z) (m : ℕ → ℕ) :
    ∃ (r : ℕ → ℕ) (b : Fin 1 → K), StrictMono r ∧
      ∀ n, f.shift P.π c z (m (r n)) = b := by
  have hfin := f.finite_shifts P.π P.kernel hz
  have h : ∃ᶠ n in atTop, ∃ b ∈ Set.range (f.shift P.π c z), f.shift P.π c z (m n) = b :=
    (Eventually.of_forall fun n => ⟨_,⟨m n,rfl⟩,rfl⟩).frequently
  obtain ⟨b,_,hb⟩ := (frequently_exists_finite hfin).mp h
  obtain ⟨r,hr,hb⟩ := extraction_of_frequently_atTop hb
  exact ⟨r,b,hr,hb⟩

theorem observe_half (m : ℕ → ℕ) (b : Fin 1 → K)
    (hb : ∀ n, f.shift P.π c z (m n) = b) :
    emit K (fun n => (MvPolynomial.eval (z (f.M*m n+c)) gapPoly : K)) =
      observe f (constantGerm K) P z m (half f P b) := by
  have h (j : Fin 1) : constantGerm K (b j) = emit K (fun n => f.shift P.π c z (m n) j) := by
    simp only [hb]
    rfl
  have e := observe_coordinates f P (RingHom.id K) (constantGerm K) (fun _ => rfl) z m b h
  simp only [half,substitution,gapPoly,map_sub,map_pow,MvPolynomial.map_X,MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval_X,e]
  rw [← map_pow,← map_sub]
  apply congrArg (emit K)
  funext n
  simp

theorem half_eval (H : PrimeBound f) (hpos : 0 < f.s) (hc : c < f.M)
    (hP : P.π = pick 2 (by decide : 0 < 2)) (hi : P.pick 0 = 0) (hr : RowsRobust f P)
    (hz : BoundedRoundingAt a z) (he : Sublinear id (fun m => logErrorAt a m (z m))) :
    let b n := MvPolynomial.eval (z (f.M*n+c)) gapPoly
    (∀ᶠ n in atTop, b n ≠ 0) ∧
    Sublinear id (fun n => logR1 (b n) - Real.log |(b n:ℝ)|) ∧
    Sublinear id (fun n => logsf (b n) - Real.log |(b n:ℝ)|) ∧
    Sublinear id (fun n => lograd (b n) - Real.log |(b n:ℝ)|) := by
  intro b
  apply refine_values b (fun n => Real.log |(b n : ℝ)|)
  intro m hm
  obtain ⟨r,t,hr',ht⟩ := select_shift f P z hz m
  let _ : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have hsq : Squarefree (half f P t) :=
    substitution_squarefree f P (RingHom.id K) t hr (gapPoly_squarefree K)
  have htime : StrictMono (fun n => f.M*(m ∘ r) n+c) :=
    fun _ _ h => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (hm (hr' h)) f.pos) _
  exact ⟨r,H.eval_all hpos hc P z (hm.comp hr') (he.restrict htime)
    (constantGerm K) (finite_constant K) (fun _ => rfl) (small_fixed (hm.comp hr'))
    _ hsq.ne_zero hsq (fun n => b (m (r n))) (observe_half f P z (m ∘ r) t ht)
    (theta_half f P hP hi t)⟩

end RPH.SimplePrime.Gap
