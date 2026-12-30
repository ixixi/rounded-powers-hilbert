module

public import RPH.SeriesSpec
public import RPH.RootConstants

@[expose] public section


/-! Descent and re-specialization following geometric splitting. -/
noncomputable section
open Filter Polynomial RPH.Parameters RPH.Constants
open scoped Classical
namespace RPH.Series
variable {k : ℕ} {E C L K : Type} [Field E] [Field C] [Field L] [Field K]

theorem descend_root [Algebra E C] [Algebra.IsAlgebraic E C] [IsAlgClosed C] [CharZero E]
    {p : (Functions k E)[X]} [Fact (Irreducible p)] {x : Functions k C}
    (hx : p.eval₂ (changeField k (algebraMap E C)) x = 0) :
    ∃ w : Functions k (AdjoinRoot p),
      p.eval₂ (changeField k ((AdjoinRoot.of p).comp (algebraMap E _))) w = 0 := by
  let L := AdjoinRoot p
  let u := AdjoinRoot.of p
  let : CharZero L := charZero_of_injective_ringHom (u.comp (algebraMap E _)).injective
  let v : L →+* Functions k C := AdjoinRoot.lift _ _ hx
  let : Algebra L (Functions k C) := v.toAlgebra
  have he : (algebraMap L (Functions k C)).comp u = changeField k (algebraMap E C) :=
    AdjoinRoot.lift_comp_of hx
  obtain ⟨ι,w,hι,hw⟩ := Presentation.fixed_presentation u he (AdjoinRoot.root p)
  change changeField k ι (v _) = _ at hw
  rw [show v (AdjoinRoot.root p) = x from AdjoinRoot.lift_root hx] at hw
  refine ⟨w,(changeField k (algebraMap L (AlgebraicClosure L))).injective ?_⟩
  have hcomp (σ : L →+* AlgebraicClosure L) (u : E →+* L) :
      (changeField k σ).comp (changeField k u) = changeField k (σ.comp u) :=
    RingHom.ext fun q => change_comp u σ q
  have hcomp' : (changeField k ι).comp (changeField k (algebraMap E C)) =
      changeField k (ι.comp (algebraMap E C)) := RingHom.ext fun q => change_comp (algebraMap E C) ι q
  have ht := congrArg (changeField k ι) hx
  rw [hom_eval₂,hcomp',hι,hw,map_zero] at ht
  rw [hom_eval₂,hcomp,map_zero]
  exact ht

theorem no_specialized_root (φ : E →+* Sequences K)
    {F : Family k E} {Q : ℕ → Family k K} (h : represents φ F Q)
    (hn : ∀ᶠ n in atTop, ∀ x, ¬(generic (Q n)).IsRoot x)
    (ρ : L →+* Sequences K) (ι : E →+* L) (hρ : ρ.comp ι = φ)
    (w : Functions k L) :
    (generic F).eval₂ (changeField k ι) w ≠ 0 := by
  intro he
  have ht := congrArg (fresh k ρ) he
  rw [hom_eval₂,map_zero] at ht
  have hcomp : (fresh k ρ).comp (changeField k ι) = fresh k φ := by
    rw [← hρ]
    apply RingHom.ext
    intro q
    exact fresh_change ρ ι q
  obtain ⟨x,hx⟩ : ∃ x : ℕ → Functions k K, fresh k ρ w = ↑x :=
    Germ.inductionOn (fresh k ρ w) fun x => ⟨x,rfl⟩
  rw [hcomp,hx,evaluate,h.generic φ] at ht
  have hs : ∀ᶠ n in atTop, (generic (Q n)).IsRoot (x n) := Germ.coe_eq.mp ht
  obtain ⟨n,hh,hh'⟩ := (hs.and hn).exists
  exact hh' _ hh

theorem exclude [Algebra E C] [Algebra.IsAlgebraic E C] [IsAlgClosed C] [CharZero E]
    (φ : E →+* Sequences K) {F : Family k E} {Q : ℕ → Family k K} (h : represents φ F Q)
    (hi : ∀ᶠ n in atTop, Irreducible (generic (Q n)))
    (hd : ∀ᶠ n in atTop, 2 ≤ (Q n).natDegree) {z : ℕ → Fin k → ℤ} (hz : dominates φ z)
    (y : ℕ → K) (hy : ∀ᶠ n in atTop, (specialize (Q n) (z n)).IsRoot (y n))
    (x : Functions k C) (hx : (generic F).eval₂ (changeField k (algebraMap E C)) x = 0) :
    False := by
  let : Fact (Irreducible (generic F)) := ⟨generic_irreducible φ h hi⟩
  obtain ⟨ρ,hρ,_⟩ := root_model φ h hz y hy
  obtain ⟨w,hw⟩ := descend_root hx
  refine no_specialized_root φ h ?_ ρ _ hρ w hw
  filter_upwards [hi,hd] with n hi' hd'
  exact fun _ => hi'.not_isRoot_of_natDegree_ne_one (by rw [generic_degree];omega)

end RPH.Series
