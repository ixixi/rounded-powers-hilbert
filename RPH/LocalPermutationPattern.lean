module

public import RPH.LocalPermutationStem
public import RPH.LocalPermutationInner

@[expose] public section


/-! The two conclusions on lifts used by the block permutation argument. -/
noncomputable section
open Polynomial Equiv Topology RPH.RationalCover
open RPH.Meridian (Radius Based)
open scoped Classical unitInterval
namespace RPH.LocalPermutation

variable {E : Type} [TopologicalSpace E] {V : Finset ℂ} {π : E → Base V}
  {p q : ℂ[X]} {d : ℕ} {v : ↥V} {t : Base V} {J : Type} {m : Perm J} {x : J → ℂ}

def Pattern (h : Regular p q V d) (D : Tower p q π)
    (e : J ≃ Fiber p q V t) (m : Perm J) (x : J → ℂ) (γ : Path t t) : Prop :=
  (∀ i, h.covering.monodromy (.mk γ) (e i) = e (m i)) ∧
  ∀ i (y : π ⁻¹' {t}), D.block y = e i → OrdinaryAt (fun z => (D.r z).val) (x i) →
    (m i = i → D.cov.monodromy (.mk γ) y = y) ∧
    D.cov.monodromy (.mk γ) (D.cov.monodromy (.mk γ) y) = y

theorem Track.pattern (h : Regular p q V d) (D : Tower p q π) {R : Radius v}
    (T : Track p q R m) (hinv : ∀ i, m (m i) = i) (hc : ∀ i, x (m i) = x i)
    (U : ℂ → Set ℂ) (hs : ∀ a, OrdinaryAt (fun z => (D.r z).val) a →
      Safe (fun z => (D.r z).val) (U a))
    (hu : ∀ i t, (T.path i t).val ∈ U (x i)) : Pattern h D T.e m x R.circle := by
  refine ⟨T.transport h,?_⟩
  intro i y hy ho
  obtain ⟨A,h0,h1,ha⟩ := D.block_lift h R T y i hy
  have hA (t : I) : (D.r (A t)).val ∈ U (x i) := by rw [ha]; exact hu i t
  have hs' := hs _ ho
  constructor
  · intro hmi
    have hd := hs' A (ContinuousMap.const I (A 1)) hA (fun _ => hA 1) rfl (by
      change (D.r (A 1)).val = (D.r (A 0)).val
      rw [ha,ha,T.finish,T.start,hmi])
    exact Subtype.ext (h1.symm.trans (hd.trans h0))
  · have he : D.block (D.cov.monodromy (.mk R.circle) y) = T.e (m i) := by
      apply Subtype.ext
      change D.r _ = _
      rw [← h1,ha,T.finish]
    obtain ⟨B,h0',h1',hb⟩ := D.block_lift h R T _ _ he
    have hB (t : I) : (D.r (B t)).val ∈ U (x i) := by
      rw [hb,← hc i]; exact hu _ t
    have hd := hs' A B hA hB (h1.trans h0'.symm) (by
      change (D.r (B 1)).val = (D.r (A 0)).val
      rw [ha,hb,T.finish,T.start,hinv])
    exact Subtype.ext (h1'.symm.trans (hd.trans h0))

theorem Pattern.based (h : Regular p q V d) (D : Tower p q π) (b : Based t v)
    (e : J ≃ Fiber p q V b.radius.start) (hP : Pattern h D e m x b.radius.circle) :
    Pattern h D (e.trans (along h.covering b.stem).symm) m x b.loop := by
  let f := along h.covering b.stem
  let g := along D.cov b.stem
  have hm (y : Fiber p q V t) :
      f (h.covering.monodromy (.mk b.loop) y) = h.covering.monodromy (.mk b.radius.circle) (f y) :=
    stem _ b y
  have hn (y : π ⁻¹' {t}) :
      g (D.cov.monodromy (.mk b.loop) y) = D.cov.monodromy (.mk b.radius.circle) (g y) :=
    stem _ b y
  constructor
  · intro i
    apply f.injective
    change f (h.covering.monodromy _ (f.symm (e i))) = f (f.symm (e (m i)))
    rw [hm,apply_symm_apply,apply_symm_apply,hP.1]
  · intro i y he ho
    have ha : D.block (g y) = e i :=
      (D.along_block h b.stem y).trans (f.eq_symm_apply.mp he)
    obtain ⟨hf,hs⟩ := hP.2 i (g y) ha ho
    constructor
    · exact fun hmi => g.injective ((hn y).trans (hf hmi))
    · apply g.injective
      rw [hn,hn,hs]

theorem Family.pattern [Finite J] (S : Family p q v.val x m) (h : Regular p q V d)
    (D : Tower p q π) (hcard : Nat.card J = d) (hinv : ∀ i, m (m i) = i) (t : Base V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b : Based t v, b.radius.r < δ →
      ∃ e : J ≃ Fiber p q V t, Pattern h D e m x b.loop := by
  let r := fun z => (D.r z).val
  have hh (a : ℂ) : ∃ U ∈ 𝓝 a, OrdinaryAt r a → Safe r U := by
    by_cases h : OrdinaryAt r a
    · obtain ⟨U,hU,hu⟩ := h
      exact ⟨U,hU,fun _ => hu⟩
    · exact ⟨Set.univ,Filter.univ_mem,fun he => (h he).elim⟩
  choose U hU hu using hh
  obtain ⟨δ,hδ,hT⟩ := S.tracks h hcard U hU
  refine ⟨δ,hδ,?_⟩
  intro b hb
  obtain ⟨T,ht⟩ := hT b.radius hb
  have hc (i : J) : x (m i) = x i := by
    simpa only [neg_zero,S.center] using (S.turn i 0).symm
  exact ⟨_,Pattern.based h D b _ (T.pattern h D hinv hc U hu ht)⟩

end RPH.LocalPermutation
