module

public import RPH.FreeClosurePairAction
public import RPH.FreeClosureProductChart
public import RPH.FreeClosureProductChoice

@[expose] public section


/-! Twisted exchanges leave each algebraic Laurent function fixed. -/
noncomputable section
open scoped Classical
namespace RPH.FreeClosure
open Coordinate

attribute [local instance 2000] chartAlgebra

variable {s d N : ℕ} {K : Type} [Field K] [Algebra ℂ K]

def lifted (s : ℕ) (ρ : ℂˣ) := fill ρ (@Y s)

def prodVars (s N : ℕ) (ρ : ℂˣ) := powered N (lifted s ρ)

theorem lifted_at {R : Type} [CommRing R] [Algebra ℂ R] (ρ : ℂˣ) (y : Index s → Rˣ)
    (hy : ∏ k, y k = cunit _ ρ) :
    push (atUnits (y ∘ Sum.inl)) ∘ lifted s ρ = y := by
  rw [lifted,fill_map]
  convert recover ρ y hy using 2
  funext k
  simp

theorem product_at {R : Type} [CommRing R] [Algebra ℂ R] (ρ : ℂˣ) (y : Index s → Rˣ)
    (hy : ∏ k, y k = cunit _ ρ) :
    atUnits (y ∘ Sum.inl) ∘ topE d (prodVars s N ρ) = topE d (powered N y) := by
  rw [topE_map,prodVars,powered_map,lifted_at ρ y hy]

theorem twisted_at {R : Type} [CommRing R] [Algebra ℂ R] (ρ : ℂˣ) (y : Index s → Rˣ)
    (hy : ∏ k, y k = cunit _ ρ) (a : ℂˣ) (i j : Index s) :
    push (atUnits (y ∘ Sum.inl)) ∘ twist a i j (lifted s ρ) = twist a i j y := by
  rw [twist_map,lifted_at ρ y hy]

theorem twist_fill {R : Type} [CommRing R] [Algebra ℂ R] (ρ a : ℂˣ) (i j : Index s)
    (y : Fin s → Rˣ) : ∏ k, twist a i j (fill ρ y) k = cunit R ρ := by
  rw [twist_product,fill_product]

set_option maxHeartbeats 400000 in
theorem product_fixed (hd : d ≤ s+1) (hn : 0 < N) (ρ : ℂˣ)
    (p : A (s+2)) (hp : Over (topE d (prodVars (s+2) N ρ)) p)
    (i j : Index (s+2)) (hij : i ≠ j) (a : ℂˣ) (ha : a ^ N = 1) :
    atUnits (twist a i j (lifted (s+2) ρ) ∘ Sum.inl) p = p := by
  obtain ⟨v,hv,hij',h⟩ := twist_chart hd hn ρ a ha i j hij
  refine specialize_fixed _ _ hp _ ?_ (v ∘ Sum.inl) ?_ ?_
  · have ht := twist_fill (R := A (s+2)) ρ a i j (@Y (s+2))
    unfold lifted
    rw [product_at ρ _ ht,twist_powered a ha,topE_perm]
    rfl
  · rw [product_at ρ _ hv]
    exact h
  · have he := (twisted_at ρ v hv a i j).trans (twist_fixed a i j hij v hij')
    exact fun k => congrFun he (.inl k)

theorem product_transitive (hd : d ≤ s+1) (hn : 0 < N) (ρ : ℂˣ)
    (p : A (s+2)) (hp : Over (topE d (prodVars (s+2) N ρ)) p)
    (f g : A (s+2) →ₐ[ℂ] K) (π : Equiv.Perm (Index (s+2)))
    (h : ∀ i, f (prodVars (s+2) N ρ i) = g (prodVars (s+2) N ρ (π i))) :
    f p = g p := by
  let x := push f ∘ Y
  let y := push g ∘ Y
  have hf : atUnits x = f := units_ext (by intro i; rw [atUnits_Y]; rfl)
  have hg : atUnits y = g := units_ext (by intro i; rw [atUnits_Y]; rfl)
  have hp' : ∀ k, powered N (fill ρ x) k = powered N (fill ρ y) (π k) := by
    intro k
    have h' : (f ∘ prodVars (s+2) N ρ) k = (g ∘ prodVars (s+2) N ρ) (π k) := h k
    rw [prodVars,powered_map,powered_map,lifted,fill_map,fill_map] at h'
    exact h'
  rw [← hf,← hg]
  refine product_choice hn ρ (fun z => atUnits z p) ?_ x y π hp'
  intro v hv i j hij a ha
  refine change_tuple _ _ (product_fixed hd hn ρ p hp i j hij a ha) _ _ ?_
  exact fun k => congrFun (twisted_at ρ v hv a i j) (.inl k)

end RPH.FreeClosure
