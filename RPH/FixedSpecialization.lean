module

public import DiophantineApproximation.SubspaceTheorem
public import RPH.GeometricConclusions
public import RPH.RegularFinite

@[expose] public section


/-! Application of the fixed-form theorem and simultaneous choice of the
finite tests before the choice of rounding, over every number field. -/
noncomputable section
open RPH.Moving RPH.Series RPH.Covers RPH.Projection RPH.GeometricField
namespace RPH.Specialization

theorem fixed (K : Type) [Field K] [NumberField K] : FixedST K := by
  intro J _ _ S L hi hf δ hδ
  exact NumberField.exists_finset_submodule_of_approxProd_le
    Finset.univ S L (fun v _ => hi v) hf hδ

variable {k : ℕ} {K : Type} [Field K] [NumberField K] {a : Fin k → ℝ}
  (f : Frame a K) {z : ℕ → Fin k → ℤ}

theorem uniform (hg : f.Good) (hp : Purity f.s) (hb : PoleBound f) (hs : EtaleSplits f.s) :
    Uniform a :=
  Series.uniform f (fixed K) hg hp hb hs

theorem tuple (hp : Purity f.s) (hb : PoleBound f) (hs : EtaleSplits f.s)
    (hz : BoundedRounding a z) :
    (f.Good ↔ UH ℚ z) ∧ (UH ℚ z ↔ AllUH z) ∧ (AllUH z ↔ Uniform a) := by
  obtain ⟨h₁,h₂,h₃⟩ := Covers.tuple f (fixed K) hp hb hs hz
  exact ⟨h₁,⟨fun h => h₃ (h₂.mp h),fun h => h ℚ⟩,⟨fun h => h₂.mp (h ℚ),h₃⟩⟩

theorem independent {E : Type} [Field E] [NumberField E] (g : Frame a E)
    (hp : Purity f.s) (hb : PoleBound f) (hs : EtaleSplits f.s)
    (hp' : Purity g.s) (hb' : PoleBound g) (hs' : EtaleSplits g.s) :
    f.Good ↔ g.Good :=
  (tuple f hp hb hs (boundedRounding_floor a)).1.trans
    (tuple g hp' hb' hs' (boundedRounding_floor a)).1.symm

theorem finite_tuple :
    ∃ (D L : Fin f.M → ℕ)
      (P : ∀ c : Fin f.M, Split (f.W c) (D c) (L c)) (S : Fin f.M → Finset ℕ),
      (∀ c, D c + L c = k ∧ Module.finrank K (f.W c) = L c ∧ ∀ p ∈ S c, p.Prime) ∧
      (f.Good ↔ ∀ c, checkClass (f.pullback (P c).π c 1) (S c)) ∧
      (Purity f.s → PoleBound f → EtaleSplits f.s →
        ∀ u, BoundedRounding a u →
          ((∀ c, checkClass (f.pullback (P c).π c 1) (S c)) ↔ UH ℚ u) ∧
          (UH ℚ u ↔ AllUH u) ∧ (AllUH u ↔ Uniform a)) := by
  obtain ⟨D,L,P,S,h,hg⟩ := finite_criterion f
  refine ⟨D,L,P,S,h,hg,fun hp hb hs u hu => ?_⟩
  obtain ⟨ht,h'⟩ := tuple f hp hb hs hu
  exact ⟨hg.symm.trans ht,h'⟩

theorem threshold {X : ℝ} (hX : 1 < X) (ha : IsAlgebraic ℚ X) (hk : 0 < k) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (g : Frame (consecutive X k) L)
      (x : L), g.incl x = X ∧
      (0 < Rank.collapse g.incl x → 2 * Rank.collapse g.incl x ∣ g.M) ∧
      (Purity g.s → PoleBound g → EtaleSplits g.s →
        ∀ u, BoundedRounding (consecutive X k) u →
          (BelowThreshold g.incl x k ↔ UH ℚ u) ∧
          (UH ℚ u ↔ AllUH u) ∧ (AllUH u ↔ Uniform (consecutive X k))) := by
  obtain ⟨L,_,_,g,x,he,hd,h⟩ := Covers.threshold hX ha hk
  refine ⟨L,inferInstance,inferInstance,g,x,he,hd,?_⟩
  intro hp hb hs u hu
  obtain ⟨h₁,h₂,h₃⟩ := h (fixed L) hp hb hs u hu
  exact ⟨h₁,⟨fun e => h₃ (h₂.mp e),fun e => e ℚ⟩,⟨fun e => h₂.mp (e ℚ),h₃⟩⟩

theorem full (hp : Purity f.s) (hb : PoleBound f) (hs : EtaleSplits f.s)
    (ha : ∀ i, 1 < a i) (hinj : Function.Injective a) (hni : ∀ i, ¬ IsIntegral ℤ (a i)) :
    Uniform a ∧ ∀ u, BoundedRounding a u → AllUH u :=
  Covers.full f (fixed K) hp hb hs ha hinj hni

theorem lift (hp : Purity f.s) (hb : PoleBound f) : LiftEtale f :=
  Series.lift f (fixed K) hp hb

section Generic
open Filter NumberField Height
open RPH.Moving RPH.Projection RPH.Parameters RPH.GenericGerms RPH.GenericLaurent
variable {k p l c : ℕ} {K ι : Type} [Field K] [NumberField K] [Finite ι]
    {a : ℕ → Fin k → ℝ} (f : LocalFrame a K) {m : ℕ → ℕ}

theorem generic_rows (P : Split (f.W c) p l) (z : ℕ → Fin k → ℤ) (hm : StrictMono m)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))))
    (x : ℕ → ι → K) (hx : ∀ i, Sublinear m (fun n => logHeight₁ (x n i))) (h : Generic x) :
    GenericApplications.GenericRows f P z m x :=
  GenericApplications.generic_rows f (fixed K) P z hm he x hx h

theorem dominates (h : f.GoodAt c) (P : Split (f.W c) p l)
    (z : ℕ → Fin k → ℤ) (hm : StrictMono m)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))))
    (x : ℕ → ι → K) (hx : ∀ i, Sublinear m (fun n => logHeight₁ (x n i))) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ L : Type, ∃ _ : Field L, ∃ φ : L →+* Sequences K,
      Series.dominates φ (fun n => z (f.M*m (r n)+c)) ∧
      ∀ i, ∃ u : L, φ u = GenericGerms.emit K (fun n => x (r n) i) :=
  GenericDominance.small_parameters f (fixed K) h P z hm he x hx

theorem rational_parameters (h : f.GoodAt c)
    (P : Split (f.W c) p l) (z : ℕ → Fin k → ℤ) (hm : StrictMono m)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))))
    (x : ℕ → ι → ℚ)
    (hx : ∀ i, Sublinear m (fun n => logHeight₁ (algebraMap ℚ K (x n i)))) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ L : Type, ∃ _ : Field L, ∃ φ : L →+* Sequences K,
      Series.dominates φ (fun n => z (f.M*m (r n)+c)) ∧
      (∀ i, ∃ u : L, φ u = emit K (fun n => algebraMap ℚ K (x (r n) i))) ∧
      Algebra.IsAlgebraic (Series.descended (algebraMap ℚ K) φ) L ∧
      Countable L ∧ GenericIndependence.SmallMap (m ∘ r) φ ∧
      ∃ (ρ : K →+* L) (b : Fin p → L),
        (∀ a, φ (ρ a) = emit K (fun _ => a)) ∧
        (∀ j, φ (b j) = emit K (fun n => f.shift P.π c z (m (r n)) j)) ∧
        ∀ F, F ≠ 0 → IsUnit (observe f φ P z (m ∘ r) F) :=
  GenericAlgebraic.rational_parameters f (fixed K) h P z hm he x hx

end Generic
section Move
open Filter Module NumberField Height
open scoped Topology
variable {K ι E V : Type} [Field K] [NumberField K] [Fintype ι]
    [Field E] [AddCommGroup V] [Module K V] [Module E V]
    [Algebra K E] [IsScalarTower K E V]
theorem moving_from_external [Nonempty ι] (S : Finset (FinitePlace K))
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (b : Basis ι E V) (ev : ℕ → V → K) (p : E → ℕ → K)
    (hdom : PartialLinear K ev)
    (hev : ∀ w, w ≠ 0 → ∀ᶠ n : ℕ in atTop, ev n w ≠ 0)
    (hmul : ∀ a w, ∀ᶠ n : ℕ in atTop, ev n (a • w) = p a n * ev n w)
    (hsmall : ∀ a, Sublinear m (fun n => logHeight₁ (p a n)))
    (hout : Sublinear m (fun n => outsidePlus S (fun i => ev n (b i))))
    {C : ℝ} (hC : 0 < C)
    (hh : ∀ᶠ n : ℕ in atTop, ∀ i, logHeight₁ (ev n (b i)) / (m n:ℝ) ≤ C) :
    MovingLower E (fun (v : Moving.Place S) w n => localLog v (ev n w) / (m n:ℝ)) ι := by
  exact moving_partial (fixed K) S hm b ev p hdom hev hmul hsmall hout hC hh

end Move
end RPH.Specialization
