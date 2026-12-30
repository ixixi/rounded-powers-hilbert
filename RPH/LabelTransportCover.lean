module

public import RPH.LabelTransport
public import RPH.RationalCoverSheets

@[expose] public section


/-! From loops on a punctured line to the simultaneous permutations of lifts. -/
noncomputable section
open Equiv Polynomial
open RPH.RationalCover
open scoped Classical
namespace RPH.LabelTransport

variable {I J D H A S T : Type*} [Group H]

theorem split_generators {L : Type*} (γ : L → H) (e : J ⊕ D ≃ L)
    (hg : Subgroup.closure (Set.range γ) = ⊤) :
    Subgroup.closure (Set.range (γ ∘ e ∘ Sum.inl) ∪ Set.range (γ ∘ e ∘ Sum.inr)) = ⊤ := by
  have he : Set.range (γ ∘ e ∘ Sum.inl) ∪ Set.range (γ ∘ e ∘ Sum.inr) = Set.range γ := by
    ext g
    constructor
    · rintro (⟨j,rfl⟩ | ⟨k,rfl⟩)
      · exact ⟨_,rfl⟩
      · exact ⟨_,rfl⟩
    · rintro ⟨l,rfl⟩
      obtain ⟨j,rfl⟩ := e.surjective l
      cases j with
      | inl j => exact .inl ⟨j,rfl⟩
      | inr k => exact .inr ⟨k,rfl⟩
  rw [he,hg]

def action (ρ : H →* Perm S) (f : S ≃ T) : H →* Perm T :=
  f.permCongrHom.toMonoidHom.comp ρ

theorem action_transitive (ρ : H →* Perm S) (f : S ≃ T)
    (h : ∀ x y, ∃ g ∈ ρ.range, g x = y) :
    ∀ x y, ∃ g ∈ (action ρ f).range, g x = y := by
  have he : (action ρ f).range = change f ρ.range := by
    rw [action,change,MonoidHom.range_comp]
  rw [he]
  exact transitive_change h f

theorem tree_range (ρ : H →* Perm S) (γ : J → H) (δ : D → H)
    (hg : Subgroup.closure (Set.range γ ∪ Set.range δ) = ⊤) :
    generated (ρ ∘ γ) (ρ ∘ δ) = ρ.range := by
  rw [generated,Set.range_comp,Set.range_comp,← Set.image_union,← MonoidHom.map_closure,
    hg,Subgroup.map_top]

theorem cycle_range (ρ : H →* Perm S) (γ : J → H)
    (hg : Subgroup.closure (Set.range γ) = ⊤) :
    Subgroup.closure (Set.range (ρ ∘ γ)) = ρ.range := by
  rw [Set.range_comp,← MonoidHom.map_closure,hg,Subgroup.map_top]

theorem action_over [DecidableEq I] (ρ : H →* Perm S) (τ : H →* Perm A)
    (f : S ≃ T) (e : I ≃ A) (b : T → I) (r : S → A)
    (hf : ∀ s, b (f s) = e.symm (r s))
    (hr : ∀ g s, r (ρ g s) = τ g (r s))
    (g : H) (u v : I) (ht : ∀ i, τ g (e i) = e (swap u v i)) (z : T) :
    b (action ρ f g z) = swap u v (b z) := by
  obtain ⟨s,rfl⟩ := f.surjective z
  change b (f.permCongr (ρ g) (f s)) = _
  rw [permCongr_apply,symm_apply_apply,hf,hf,hr]
  have ha := ht (e.symm (r s))
  rw [apply_symm_apply] at ha
  rw [ha,symm_apply_apply]

variable {p q : ℂ[X]} {V : Finset ℂ} {t : Base V} {N d m : ℕ} {ζ : ℂ}
variable [DecidableEq I]

abbrev powerAction (g : Regular (power p N) (power q N) V m) (e : I ≃ Fiber p q V t) :=
  action (g.covering.monodromyPerm t) (powerSheets N e)

theorem power_over (h : Regular p q V d) (g : Regular (power p N) (power q N) V m)
    (e : I ≃ Fiber p q V t) (γ : FundamentalGroup (Base V) t) (u v : I)
    (ht : ∀ i, h.covering.monodromyPerm t γ (e i) = e (swap u v i))
    (s : RootSheets N (values e)) :
    (powerAction g e γ s).val.1 = swap u v s.val.1 :=
  action_over _ _ (powerSheets N e) e (fun s => s.val.1) (raiseFiber N)
    (fun _ => rfl) (raise_transport h g) γ u v ht s


variable [Fintype I] [Nonempty I] [Fintype J] [NeZero N]

theorem power_product_loop (hζ : IsPrimitiveRoot ζ N) (h : Regular p q V d)
    (g : Regular (power p N) (power q N) V m) (hz : AvoidZero p q V)
    (e : I ≃ Fiber p q V t) (u v : J → I) (hne : ∀ j, u j ≠ v j)
    (hn : Fintype.card J = Fintype.card I)
    (γ : J → FundamentalGroup (Base V) t) (hg : Subgroup.closure (Set.range γ) = ⊤)
    (ht : ∀ j i, h.covering.monodromyPerm t (γ j) (e i) = e (swap (u j) (v j) i))
    (ho : ∀ j s, s.val.1 ≠ u j → s.val.1 ≠ v j → powerAction g e (γ j) s = s)
    (hs : ∀ j s, powerAction g e (γ j) (powerAction g e (γ j) s) = s)
    (π τ : Perm I) (y z : I → ℂ) (hy : ∀ k, (y k)^N = values e (π k))
    (hw : ∀ k, (z k)^N = values e (τ k)) (ρ : ℂ) (hyρ : ∏ k, y k = ρ) (hzρ : ∏ k, z k = ρ) :
    ∃ α : FundamentalGroup (Base V) t,
      ∀ k, powerAction g e α ⟨(π k,y k),hy k⟩ = ⟨(τ k,z k),hw k⟩ := by
  have he := cycle_range (powerAction g e) γ hg
  have T := action_transitive _ (powerSheets N e) (g.transitive t)
  rw [← he] at T
  obtain ⟨σ,hσ,hσ'⟩ := fixed_product hζ (values_ne hz e) u v (powerAction g e ∘ γ) hne hn
    (fun j => power_over h g e (γ j) _ _ (ht j)) ho hs (fun j => deck_commutes g hζ e (γ j))
    T π τ y z hy hw ρ hyρ hzρ
  rw [he] at hσ
  obtain ⟨α,rfl⟩ := hσ
  exact ⟨α,hσ'⟩

theorem free_loop (hζ : IsPrimitiveRoot ζ N) (h : Regular p q V d)
    (g : Regular (power p N) (power q N) V m) (hz : AvoidZero p q V)
    (e : I ≃ Fiber p q V t) (u v : J → I) (hne : ∀ j, u j ≠ v j)
    (hn : Fintype.card J + 1 = Fintype.card I)
    (γ : J → FundamentalGroup (Base V) t) (δ : Unit → FundamentalGroup (Base V) t)
    (hg : Subgroup.closure (Set.range γ ∪ Set.range δ) = ⊤)
    (ht : ∀ j i, h.covering.monodromyPerm t (γ j) (e i) = e (swap (u j) (v j) i))
    (ho : ∀ j s, s.val.1 ≠ u j → s.val.1 ≠ v j → powerAction g e (γ j) s = s)
    (hs : ∀ j s, powerAction g e (γ j) (powerAction g e (γ j) s) = s)
    (w : Unit → I) (hl : ∀ l s, s.val.1 ≠ w l → powerAction g e (δ l) s = s)
    (π τ : Perm I) (y z : I → ℂ) (hy : ∀ k, (y k)^N = values e (π k))
    (hw : ∀ k, (z k)^N = values e (τ k)) :
    ∃ α : FundamentalGroup (Base V) t,
      ∀ k, powerAction g e α ⟨(π k,y k),hy k⟩ = ⟨(τ k,z k),hw k⟩ := by
  have he := tree_range (powerAction g e) γ δ hg
  have T := action_transitive _ (powerSheets N e) (g.transitive t)
  rw [← he] at T
  obtain ⟨σ,hσ,hσ'⟩ := free_ordered hζ (values_ne hz e) u v (powerAction g e ∘ γ) hne hn
    (fun j => power_over h g e (γ j) _ _ (ht j)) ho hs
    (powerAction g e ∘ δ) w hl T π τ y z hy hw
  rw [he] at hσ
  obtain ⟨α,rfl⟩ := hσ
  exact ⟨α,hσ'⟩

end RPH.LabelTransport
