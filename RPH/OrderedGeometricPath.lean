module

public import RPH.OrderedGeometricAvoid
public import RPH.OrderedGeometricCharts
public import RPH.OrderedPath
public import RPH.OrderedConnected
public import Mathlib.Topology.ContinuousMap.Units

@[expose] public section


/-! A path of the remaining coefficients lifts to the actual localized
coordinate ring. Its endpoints induce the original embedding on all
coefficients, including the algebraic closure of the prefix field. -/
noncomputable section
open Polynomial
open scoped unitInterval
namespace RPH.Ordered.Geometric
open Family
variable {D B : Type} [CommRing D] [CommRing B] [Algebra D B]
  {s m d : ℕ} {φ : D →+* ℂ} {i : Params (s+1) ℂ →+* D} {r : Params (s+1) ℂ}

def ev (u : I) : C(I,ℂ) →+* ℂ where
  toFun f := f u
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem lift_path {hd : d ≤ s+1} (hd' : d ≤ s) (ha : Allows hd r i φ)
    (w : I → Fin (s+1) → ℂ) (hw : ∀ j, Continuous fun u => w u j)
    (h0 : w 0 = (φ.comp i) ∘ MvPolynomial.X) (h1 : w 1 = (φ.comp i) ∘ MvPolynomial.X)
    (hp : ∀ u, w u ∘ Fin.castSucc = ((φ.comp i) ∘ MvPolynomial.X) ∘ Fin.castSucc)
    (hr : ∀ u, MvPolynomial.eval₂ ((φ.comp i).comp MvPolynomial.C) (w u) r ≠ 0) :
    ∃ ψ : I → D →+* ℂ, (∀ a, Continuous fun u => ψ u a) ∧ ψ 0 = φ ∧ ψ 1 = φ ∧
      (∀ u j, ψ u (i (MvPolynomial.X j)) = w u j) ∧
      ∀ u c, ψ u (i (MvPolynomial.C c)) = φ (i (MvPolynomial.C c)) := by
  let a := algebraMap ℂ C(I,ℂ)
  let c := (φ.comp i).comp MvPolynomial.C
  let f : Params (s+1) ℂ →+* C(I,ℂ) :=
    MvPolynomial.eval₂Hom (a.comp c) fun j => ⟨fun u => w u j,hw j⟩
  have hx (j u) : f (MvPolynomial.X j) u = w u j := by simp [f]
  have hc (b u) : f (MvPolynomial.C b) u = c b := by unfold f; rw [MvPolynomial.eval₂Hom_C];rfl
  have h : f.comp (first hd) = (a.comp (φ.comp i)).comp (first hd) := by
    apply MvPolynomial.ringHom_ext
    · intro b
      apply ContinuousMap.ext
      intro u
      simpa only [first,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
        MvPolynomial.rename_C] using! hc b u
    intro j
    apply ContinuousMap.ext
    intro u
    simp only [first,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
      MvPolynomial.rename_X,hx]
    exact congrFun (hp u) (Fin.castLE hd' j)
  have hf (u) : (ev u).comp f = MvPolynomial.eval₂Hom c (w u) := by
    apply MvPolynomial.ringHom_ext
    · intro b
      rw [MvPolynomial.eval₂Hom_C]
      exact hc b u
    intro j
    simp only [MvPolynomial.eval₂Hom_X']
    exact hx j u
  have hu : IsUnit (f r) := by
    apply (f r).isUnit_iff_forall_ne_zero.mpr
    intro u
    change ((ev u).comp f) r ≠ 0
    rw [hf]
    exact hr u
  obtain ⟨b,hb,he⟩ := ha a f h hu
  have endpt (u) (h : w u = (φ.comp i) ∘ MvPolynomial.X) : (ev u).comp b = φ := by
    apply he _ (RingHom.ext fun _ => rfl)
    apply MvPolynomial.ringHom_ext (fun x => hc x u)
    intro j
    exact (hx j u).trans (congrFun h j)
  refine ⟨fun u => (ev u).comp b,fun x => (b x).continuous,endpt 0 h0,endpt 1 h1,?_,?_⟩
  · intro u j
    change (b.comp i) (MvPolynomial.X j) u = _
    rw [hb,hx]
  intro u t
  change (b.comp i) (MvPolynomial.C t) u = _
  rw [hb,hc]
  rfl

end RPH.Ordered.Geometric
