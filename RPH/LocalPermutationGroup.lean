module

public import RPH.LocalPermutationGenerators
public import Mathlib.GroupTheory.Perm.ClosureSwap

@[expose] public section


/-! Local permutations and simultaneous transport for disjoint branch sets. -/
noncomputable section
open Polynomial Equiv Topology RPH.RationalCover
open RPH.Meridian (Based)
open scoped Classical
namespace RPH.LocalPermutation

variable {V : Finset ℂ} {p q : ℂ[X]} {d : ℕ} {v : ↥V} {t : Base V}

def direct (h : Regular p q V d) : Tower p q (projection p q V) :=
  ⟨h.covering,id,continuous_id,fun _ => rfl⟩

theorem Branch.swap (h : Regular p q V d) (t : Base V) (hB : Branch p q d v.val) :
    Near v (fun γ => (h.covering.monodromyPerm t γ).IsSwap) := by
  obtain ⟨δ,hδ,hh⟩ := hB.crossing h (direct h) (Equiv.refl (Fiber p q V t))
    (fun _ _ => identity_ordinary _ Subtype.val_injective _)
  refine ⟨δ,hδ,?_⟩
  intro b hb
  obtain ⟨x,y,hne,he,_⟩ := hh b hb
  exact ⟨x,y,hne,Perm.ext he⟩

theorem Unbranched.fixed (h : Regular p q V d) (t : Base V)
    (hB : Unbranched p q d v.val) :
    Near v (fun γ => h.covering.monodromyPerm t γ = 1) := by
  obtain ⟨δ,hδ,hh⟩ := hB.pattern h (direct h) t
  refine ⟨δ,hδ,?_⟩
  intro b hb
  obtain ⟨e,he⟩ := hh b hb
  apply Perm.ext
  intro y
  obtain ⟨i,rfl⟩ := e.surjective y
  exact he.1 i

theorem Near.all {J : Type} [Finite J] {P : J → FundamentalGroup (Base V) t → Prop}
    (h : ∀ j, Near v (P j)) : Near v (fun γ => ∀ j, P j γ) := by
  choose δ hp hs using h
  have hh : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ j, r < δ j := Filter.eventually_all.mpr fun j =>
    gt_mem_nhds (hp j)
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp hh
  refine ⟨ε,hε,fun b hb j => hs j b (he ?_ j)⟩
  rwa [dist_zero_right,Real.norm_eq_abs,abs_of_pos b.radius.pos]

variable {I : Type} [Fintype I] {G : Type} [Group G]
    {B : I → Type} [∀ i,Finite (B i)] [∀ i,DecidableEq (B i)]

def together (ρ : ∀ i, G →* Perm (B i)) : G →* (∀ i, Perm (B i)) where
  toFun g i := ρ i g
  map_one' := funext fun i => map_one (ρ i)
  map_mul' _ _ := funext fun i => map_mul (ρ i) _ _

theorem full_product (ρ : ∀ i, G →* Perm (B i))
    (ht : ∀ i, ∀ x y : B i, ∃ σ ∈ (ρ i).range, σ x = y)
    {J : Type} (γ : J → G) (hg : Subgroup.closure (Set.range γ) = ⊤)
    (hs : ∀ j i, ρ i (γ j) = 1 ∨ (ρ i (γ j)).IsSwap)
    (ho : ∀ j i, ρ i (γ j) ≠ 1 → ∀ k, k ≠ i → ρ k (γ j) = 1) :
    Function.Surjective (together ρ) := by
  intro σ
  change σ ∈ (together ρ).range
  apply Subgroup.pi_mem_of_mulSingle_mem
  intro i
  let T := (together ρ).range.comap (MonoidHom.mulSingle (fun j => Perm (B j)) i)
  let S := Set.range (ρ i ∘ γ) \ {1}
  have hswap : ∀ τ ∈ S, Perm.IsSwap τ := by
    rintro _ ⟨⟨j,rfl⟩,hn⟩
    exact (hs j i).resolve_left hn
  have hc : Subgroup.closure S = (ρ i).range := by
    unfold S
    rw [Subgroup.closure_sdiff_one,Set.range_comp,
      ← MonoidHom.map_closure,hg,Subgroup.map_top]
  have hl : Subgroup.closure S ≤ T := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨⟨j,rfl⟩,hn⟩
    refine ⟨γ j,?_⟩
    change together ρ (γ j) = Pi.mulSingle i (ρ i (γ j))
    funext k
    by_cases he : k = i
    · subst k
      rw [Pi.mulSingle_eq_same]
      rfl
    · rw [Pi.mulSingle_eq_of_ne he]
      exact ho j i hn k he
  apply hl
  refine (mem_closure_isSwap hswap).mpr ⟨Set.toFinite _,?_⟩
  intro x
  obtain ⟨τ,hτ,he⟩ := ht i x (σ i x)
  rw [hc]
  exact ⟨⟨τ,hτ⟩,he⟩

end RPH.LocalPermutation
