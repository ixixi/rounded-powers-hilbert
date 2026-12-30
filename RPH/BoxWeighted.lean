module

public import RPH.BoxRows

@[expose] public section


/-! All places and all widths in the arithmetic setting of the lifting problem. -/
noncomputable section
open NumberField Filter Module Height RPH.Moving RPH.Parameters RPH.GenericGerms
open RPH.GenericIndependence RPH.GenericBounds RPH.Laurent RPH.Projection RPH.GenericLaurent
open scoped Classical Topology
namespace RPH.Box
variable {k p l c L : ℕ} {a : ℕ → Fin k → ℝ} {K E Ω J : Type} [Field K] [NumberField K]
  [Field E] [Algebra K E] [Field Ω] [Fintype J] [Nonempty J]
  {m : ℕ → ℕ} {S : Finset (FinitePlace K)}
  (f : LocalFrame a K) (P : Split (f.W c) p l)
  [Algebra (FractionRing (RingOf E f.s l)) Ω]
local notation "R₀" => RingOf E f.s l
local notation "T₀" => FractionRing (RingOf E f.s l)

omit [Nonempty J] in
theorem charts (D : Data f.s l E J Ω) (hpos : 0 < f.s) (hs : Weighted.Admissible f S) :
    ∃ (L : ℕ) (C : Moving.Place S → D.Chart L),
      0 < L ∧ (∀ v, (C v).τ = Weighted.transform f E P v) ∧
      (∀ v, (C v).w = Weighted.omega f l v) ∧
      (∀ x, ∑ v, (C v).w x = 0) ∧
      (∑ v, (C v).w (C v).μ) = D.a * Weighted.total f P S D.F ∧
      0 < Weighted.total f P S D.F := by
  obtain ⟨L,hL,_,hc⟩ := Weighted.common_facet (E := E) f P S
  obtain ⟨μ,hμ,he,hw⟩ := Weighted.deleted f P hs D.prime.ne_zero D.prime.not_isUnit D.a
  exact ⟨L,fun v => ⟨hpos,hL,Weighted.transform f E P v,(fun i => hc v i.1 i.2),
    Weighted.omega f l v,μ v,hμ v⟩,hL,fun _ => rfl,fun _ => rfl,Weighted.sum_omega f hs,he,hw⟩

variable [Algebra E Ω] [IsScalarTower E (FractionRing (RingOf E f.s l)) Ω]
  [Algebra (RingOf E f.s l) Ω] [IsScalarTower (RingOf E f.s l) (FractionRing (RingOf E f.s l)) Ω]

set_option maxHeartbeats 900000 in
theorem weighted_bound (D : Data f.s l E J Ω) (hpos : 0 < f.s) (hs : Weighted.Admissible f S)
    (st : FixedST K) (φ : E →+* Sequences K) (hφ : ∀ a, φ (algebraMap K E a) = emit K (fun _ => a))
    (hm : StrictMono m) (hsmall : SmallMap m φ)
    (z : ℕ → Fin k → ℤ)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))))
    (hu : ∀ F, F ≠ 0 → IsUnit (observe f φ P z m F))
    (θ : Ω →+* Sequences K) (hθ : ∀ x : R₀, θ (algebraMap R₀ Ω x) = observe f φ P z m x)
    (G : Sequences K →ₗ[K] (ℕ → K)) (hG : ∀ x, emit K (G x) = x)
    (hg : ∀ u, Growth m (θ u))
    (hout : ∀ u : Ω, u ≠ 0 → IsIntegral R₀ u → Low S m (θ u))
    (hb : ∀ j, IsIntegral R₀ (D.b j)) (hz : D.ζ ≠ 0) (hζ : Low S m (θ D.ζ)) :
    D.a * Weighted.total f P S D.F ≤ (Fintype.card J : ℝ) *
      ∑ v, limitCost S m θ G D.b v := by
  obtain ⟨L,C,hL,hτ,hw,hprod,hmass,_⟩ := charts f P D hpos hs
  obtain ⟨O,hO⟩ := D.original hpos hL
  have hc (x : E) : θ (algebraMap E Ω x) = φ x := by
    rw [IsScalarTower.algebraMap_apply E T₀ Ω,IsScalarTower.algebraMap_apply E R₀ T₀,
      ← IsScalarTower.algebraMap_apply R₀ T₀ Ω,hθ,observe,eval_constant]
  let g (B : ℕ) (v : Moving.Place S) (x : LinearMap.range (D.projection L B)) (n : ℕ) :=
    localLog v (G (θ x) n) / (m n:ℝ)
  apply Data.cost_limit C O hprod (limitCost S m θ G D.b)
    (limitCost S m θ G (fun _ : Unit => D.ζ)) _ hmass g
  · intro B
    let := O.inhabited B
    exact moving_on_subspace st φ hφ θ hc G hG hm hsmall _ (O.imageBasis B)
      (O.finite_cost hO B θ G hG
        (fun x hx => hout _ hx (isIntegral_algebraMap))
        (fun j => hout _ (D.b.ne_zero j) (hb j)) hζ)
      (fun x => hg x _ (hG _))
  · intro B v i ε hε
    apply (C v).upper_cost B θ hg hz G hG v _ i hε
    intro x δ hδ
    rw [hw v,hτ v]
    exact WeightedObservation.local_upper f P φ z hφ hm he hu v x
      ((hG _).trans (hθ _)) hδ

end RPH.Box
