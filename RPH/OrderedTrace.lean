module

public import RPH.LocalPermutationApply

@[expose] public section


/-! Simultaneous continuation preserves the complete ordering at every
point of the path, by uniqueness of lifts and the fibre cardinality. -/
noncomputable section
open Polynomial Equiv RPH.RationalCover RPH.LabelTransport
open scoped Classical unitInterval
namespace RPH.Ordered
variable {J E : Type} [TopologicalSpace E] {p q : ℂ[X]} {V W : Finset ℂ}
  {d m N : ℕ} {t : Base V}

theorem track {r : E → Base V} (h : Regular p q V d) (g : IsCoveringMap r)
    (π : E → Total p q V) (hc : Continuous π) (he : ∀ x, projection p q V (π x) = r x)
    (e : J ≃ Fiber p q V t) (a b : J → ↥(r ⁻¹' {t}))
    (ha : ∀ j, π (a j).val = (e j).val)
    (α : FundamentalGroup (Base V) t) (hα : ∀ j, g.monodromyPerm t α (a j) = b j) :
    ∃ (γ : Path t t) (y : I → J → E),
      (∀ i, Continuous fun u => y u i) ∧ (∀ i, y 0 i = (a i).val) ∧ (∀ i, y 1 i = (b i).val) ∧
      ∀ u, ∃ e' : J ≃ Fiber p q V (γ u), ∀ i, (e' i).val = π (y u i) := by
  have hα' : ∀ j, g.monodromy α.asHom (a j) = b j := hα
  generalize α.asHom = β at hα'
  obtain ⟨γ⟩ := β
  let L (i : J) := g.liftPath γ (a i).val (γ.source.trans (a i).property.symm)
  have hL (i : J) : projection p q V ∘ (π ∘ L i) = γ := by
    funext u
    exact (he _).trans (congrFun (g.liftPath_lifts ..) u)
  refine ⟨γ,fun u i => L i u,fun i => (L i).continuous,
    fun _ => g.liftPath_zero ..,fun i => congrArg Subtype.val (hα' i),?_⟩
  intro u
  let f : J → Fiber p q V (γ u) := fun i => ⟨_,congrFun (hL i) u⟩
  have hf : Function.Injective f := by
    intro i j hij
    have H := h.covering.eq_of_comp_eq (hc.comp (L i).continuous)
      (hc.comp (L j).continuous) ((hL i).trans (hL j).symm) u (congrArg Subtype.val hij)
    have H0 := congrFun H 0
    simp only [Function.comp_apply,L,IsCoveringMap.liftPath_zero,ha] at H0
    exact e.injective (Subtype.ext H0)
  have : Finite (Fiber p q V (γ u)) := h.finite (γ u)
  refine ⟨Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨hf,?_⟩),fun _ => rfl⟩
  rw [Nat.card_congr e,h.card,h.card]


theorem track_power (h : Regular p q V d)
    (g : Regular (power p N) (power q N) V m) (e : J ≃ Fiber p q V t)
    (τ : Perm J) (a b : J → ℂ)
    (ha : ∀ i, a i ^ N = values e i) (hb : ∀ i, b i ^ N = values e (τ i))
    (α : FundamentalGroup (Base V) t)
    (hα : ∀ i, powerAction g e α ⟨(i,a i),ha i⟩ = ⟨(τ i,b i),hb i⟩) :
    ∃ (γ : Path t t) (y : I → J → ℂ),
      (∀ i, Continuous fun u => y u i) ∧ y 0 = a ∧ y 1 = b ∧
      ∀ u, ∃ e' : J ≃ Fiber p q V (γ u), ∀ i, y u i ^ N = values e' i := by
  let A := fun i => (powerSheets N e).symm ⟨(i,a i),ha i⟩
  let B := fun i => (powerSheets N e).symm ⟨(τ i,b i),hb i⟩
  have hh i : g.covering.monodromyPerm t α (A i) = B i := (powerSheets N e).eq_symm_apply.mpr (hα i)
  have hA i : raise N (A i).val = (e i).val := Subtype.ext (ha i)
  obtain ⟨γ,y,hy,h0,h1,he⟩ := track h g.covering (raise N) raise_continuous
    raise_projection e A B hA α hh
  refine ⟨γ,fun u i => (y u i).val,fun i => (hy i).subtype_val,?_,?_,fun u => ?_⟩
  · funext i
    exact congrArg Subtype.val (h0 i)
  · funext i
    exact congrArg Subtype.val (h1 i)
  obtain ⟨f,hf⟩ := he u
  exact ⟨f,fun i => congrArg Subtype.val (hf i).symm⟩

theorem track_pair (h : Regular p 1 V d) (hw : Over p V W) (hN : 0 < N)
    (g : IsCoveringMap (hw.project N)) (e : J ≃ Fiber p 1 V t)
    (τ : Perm J) (a b : J → ℂ)
    (ha : ∀ i, a i ≠ 0 ∧ a i ^ N + (a i ^ N)⁻¹ = values e i)
    (hb : ∀ i, b i ≠ 0 ∧ b i ^ N + (b i ^ N)⁻¹ = values e (τ i))
    (α : FundamentalGroup (Base V) t)
    (hα : ∀ i, pairedAction hw hN g e α ⟨(i,a i),ha i⟩ = ⟨(τ i,b i),hb i⟩) :
    ∃ (γ : Path t t) (y : I → J → ℂ),
      (∀ i, Continuous fun u => y u i) ∧ y 0 = a ∧ y 1 = b ∧
      ∀ u, ∃ e' : J ≃ Fiber p 1 V (γ u), ∀ i,
        y u i ≠ 0 ∧ y u i ^ N + (y u i ^ N)⁻¹ = values e' i := by
  let A := fun i => (hw.pairSheets N hN e).symm ⟨(i,a i),ha i⟩
  let B := fun i => (hw.pairSheets N hN e).symm ⟨(τ i,b i),hb i⟩
  have hh i : g.monodromyPerm t α (A i) = B i := (hw.pairSheets N hN e).eq_symm_apply.mpr (hα i)
  let π := hw.middle ∘ projection (pairP N) (pairQ N) W
  have hc : Continuous π := hw.middle.continuous.comp
    ((((pairP N).continuous.comp continuous_subtype_val).div
      ((pairQ N).continuous.comp continuous_subtype_val) fun x => x.property.1).subtype_mk _)
  have hA i : π (A i).val = (e i).val := Subtype.ext
    ((hw.pairFiber_val (A i)).trans (ha i).2)
  obtain ⟨γ,y,hy,h0,h1,he⟩ := track h g π hc (fun _ => rfl) e A B hA α hh
  refine ⟨γ,fun u i => (y u i).val,fun i => (hy i).subtype_val,?_,?_,fun u => ?_⟩
  · funext i
    exact congrArg Subtype.val (h0 i)
  · funext i
    exact congrArg Subtype.val (h1 i)
  obtain ⟨f,hf⟩ := he u
  exact ⟨f,fun i => ⟨pair_ne hN (y u i),(pair_ratio (y u i).property.1).symm.trans
    (congrArg Subtype.val (hf i).symm)⟩⟩
end RPH.Ordered
