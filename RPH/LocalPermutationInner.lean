module

public import RPH.RationalCoverPairSheets
public import Mathlib.Topology.Connected.TotallyDisconnected

@[expose] public section


/-! Local labels for a second covering. The arcs may cross points removed
from the intermediate line when defining the composite covering. -/
noncomputable section
open Polynomial Topology RPH.RationalCover
open scoped unitInterval
namespace RPH.LocalPermutation

variable {E : Type} [TopologicalSpace E] {p q : ℂ[X]} {V : Finset ℂ}

def Safe (r : E → ℂ) (U : Set ℂ) : Prop :=
  ∀ A B : C(I,E), (∀ t, r (A t) ∈ U) → (∀ t, r (B t) ∈ U) →
    A 1 = B 0 → r (B 1) = r (A 0) → B 1 = A 0

def OrdinaryAt (r : E → ℂ) (x : ℂ) : Prop := ∃ U ∈ 𝓝 x, Safe r U

theorem safe_of_cover {x : ℂ} (hx : x ∉ V)
    (g : IsCoveringMap (projection p q V)) (r : E → ℂ) (ι : E → Total p q V)
    (hi : Function.Injective ι) (hc : Continuous ι)
    (he : ∀ a, (projection p q V (ι a)).val = r a) : OrdinaryAt r x := by
  let X : Base V := ⟨x,hx⟩
  obtain ⟨hd,U,hxU,ho,_,H,hH⟩ := g X
  let _ : DiscreteTopology (projection p q V ⁻¹' {X}) := hd
  have hop : IsOpen (Subtype.val '' U) :=
    V.finite_toSet.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap U ho
  have hs : Safe r (Subtype.val '' U) := by
    intro A B hA hB hab has
    have hu (P : C(I,E)) (hP : ∀ t, r (P t) ∈ Subtype.val '' U) (t : I) :
        ι (P t) ∈ projection p q V ⁻¹' U := by
      obtain ⟨y,hy,e⟩ := hP t
      change projection p q V (ι (P t)) ∈ U
      rw [← show y = projection p q V (ι (P t)) from Subtype.ext (e.trans (he (P t)).symm)]
      exact hy
    let L (P : C(I,E)) (hP : ∀ t, r (P t) ∈ Subtype.val '' U) : C(I,↥(projection p q V ⁻¹' U)) :=
      ⟨fun t => ⟨ι (P t),hu P hP t⟩,(hc.comp P.continuous).subtype_mk (hu P hP)⟩
    have eq (P : C(I,E)) (hP : ∀ t, r (P t) ∈ Subtype.val '' U) :
        (H (L P hP 1)).2 = (H (L P hP 0)).2 :=
      (inferInstance : PreconnectedSpace I).constant (x := 1) (y := 0)
        ((H.continuous.comp (L P hP).continuous).snd)
    have hm : L A hA 1 = L B hB 0 := Subtype.ext (congrArg ι hab)
    have hl : L B hB 1 = L A hA 0 := by
      apply H.injective
      refine Prod.ext (Subtype.ext ?_) ?_
      · rw [hH,hH]
        apply Subtype.ext
        exact (he (B 1)).trans (has.trans (he (A 0)).symm)
      · rw [eq B hB,← hm,eq A hA]
    have hh := congrArg Subtype.val hl
    exact hi hh
  exact ⟨Subtype.val '' U, hop.mem_nhds ⟨X,hxU,rfl⟩,hs⟩

theorem identity_ordinary (r : E → ℂ) (hr : Function.Injective r) (x : ℂ) : OrdinaryAt r x :=
  ⟨Set.univ,Filter.univ_mem,fun _ _ _ _ _ he => hr he⟩

variable {N : ℕ} {f : ℂ[X]} {W : Finset ℂ} {x : ℂ}

theorem power_ordinary (hN : 0 < N) (hz : AvoidZero p q V) (hx : x ≠ 0) :
    OrdinaryAt (fun a : Total (power p N) (power q N) V => (raise N a).val) x := by
  let v : Finset ℂ := {0}
  have h : Regular X 1 v 1 :=
    polynomial one_pos natDegree_X (by simp)
  have g := (h.pow one_pos (polynomial_avoid (by simp [v])) hN).covering
  let ι : Total (power p N) (power q N) V → Total (power X N) (power 1 N) v :=
    fun a => ⟨a.val,by
      have hn : a.val ^ N ≠ 0 := hz (raise N a)
      simp only [locus,Set.mem_ofPred_eq,power_eval,eval_X,eval_one,div_one,v,Finset.mem_singleton]
      exact ⟨one_ne_zero,hn⟩⟩
  refine safe_of_cover (by simpa [v] using hx) g _ ι
    (fun _ _ he => by have hh := congrArg Subtype.val he; exact Subtype.ext hh)
    (continuous_subtype_val.subtype_mk _) ?_
  intro a
  simp only [projection,ι,raise,power_eval,eval_X,eval_one,div_one]

theorem pair_ordinary (hw : Over f V W) (hp : f.eval 2 ∈ V) (hm : f.eval (-2) ∈ V)
    (hN : 0 < N) (hx : x ≠ 2) (hx' : x ≠ -2) :
    OrdinaryAt (fun a : Total (pairP N) (pairQ N) W =>
      (hw.middle (projection (pairP N) (pairQ N) W a)).val) x := by
  let w : Finset ℂ := {2,-2}
  have g : IsCoveringMap (projection (pairP N) (pairQ N) w) :=
    ((reciprocal (by simp [w]) (by simp [w])).pow (by decide) pole_avoid hN).covering
  have sub : w ⊆ W := by
    intro z hz
    simp only [w,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact (hw _).mpr hp
    · exact (hw _).mpr hm
  let ι : Total (pairP N) (pairQ N) W → Total (pairP N) (pairQ N) w :=
    fun a => ⟨a.val,a.property.1,fun h => a.property.2 (sub h)⟩
  exact safe_of_cover (by simp [w,hx,hx']) g _ ι
    (fun _ _ he => by have hh := congrArg Subtype.val he; exact Subtype.ext hh)
    (continuous_subtype_val.subtype_mk _) (fun _ => rfl)

end RPH.LocalPermutation
