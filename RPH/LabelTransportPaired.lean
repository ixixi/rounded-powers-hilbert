module

public import RPH.LabelTransportCover
public import RPH.RationalCoverPairSheets

@[expose] public section


/-! Transporting a whole ordered tuple in the reciprocal covering. -/
noncomputable section
open Equiv Polynomial RPH.RationalCover
open scoped Classical
namespace RPH.LabelTransport
variable {I J : Type*} [DecidableEq I] {f : ℂ[X]} {V W : Finset ℂ} {t : Base V} {d N : ℕ}

abbrev pairedAction (hw : Over f V W) (hN : 0 < N) (g : IsCoveringMap (hw.project N))
    (e : I ≃ Fiber f 1 V t) :=
  action (g.monodromyPerm t) (hw.pairSheets N hN e)

theorem pair_over (hw : Over f V W) (hN : 0 < N) (h : Regular f 1 V d)
    (g : IsCoveringMap (hw.project N)) (e : I ≃ Fiber f 1 V t)
    (γ : FundamentalGroup (Base V) t) (u v : I)
    (ht : ∀ i, h.covering.monodromyPerm t γ (e i) = e (swap u v i))
    (s : PairSheets N (values e)) :
    (pairedAction hw hN g e γ s).val.1 = swap u v s.val.1 :=
  action_over _ _ (hw.pairSheets N hN e) e (fun s => s.val.1) (hw.pairFiber N)
    (fun _ => rfl) (hw.pair_transport h g) γ u v ht s

variable [Fintype I] [Nonempty I] [Fintype J]

theorem pair_loop (hw : Over f V W) (hN : 0 < N) (h : Regular f 1 V d)
    (hp : f.eval 2 ∈ V) (hm : f.eval (-2) ∈ V)
    (g : IsCoveringMap (hw.project N))
    (e : I ≃ Fiber f 1 V t) (u v : J → I) (hne : ∀ j, u j ≠ v j)
    (hn : Fintype.card J + 1 = Fintype.card I)
    (γ : J → FundamentalGroup (Base V) t) (δ : Bool → FundamentalGroup (Base V) t)
    (hg : Subgroup.closure (Set.range γ ∪ Set.range δ) = ⊤)
    (ht : ∀ j i, h.covering.monodromyPerm t (γ j) (e i) = e (swap (u j) (v j) i))
    (ho : ∀ j s, s.val.1 ≠ u j → s.val.1 ≠ v j → pairedAction hw hN g e (γ j) s = s)
    (hs : ∀ j s, pairedAction hw hN g e (γ j) (pairedAction hw hN g e (γ j) s) = s)
    (w : Bool → I) (hl : ∀ l s, s.val.1 ≠ w l → pairedAction hw hN g e (δ l) s = s)
    (π τ : Perm I) (y z : I → ℂ) (hy : ∀ k, y k ≠ 0 ∧ (y k)^N + ((y k)^N)⁻¹ = values e (π k))
    (hz : ∀ k, z k ≠ 0 ∧ (z k)^N + ((z k)^N)⁻¹ = values e (τ k)) :
    ∃ α : FundamentalGroup (Base V) t,
      ∀ k, pairedAction hw hN g e α ⟨(π k,y k),hy k⟩ = ⟨(τ k,z k),hz k⟩ := by
  let _ : NeZero N := ⟨hN.ne'⟩
  have he := tree_range (pairedAction hw hN g e) γ δ hg
  have T := action_transitive _ (hw.pairSheets N hN e) (hw.transitive hp hm hN g t)
  rw [← he] at T
  obtain ⟨σ,hσ,hσ'⟩ := pair_ordered (x := values e) (Complex.isPrimitiveRoot_exp N hN.ne')
    (fun i => fiber_avoids t hp (e i)) (fun i => fiber_avoids t hm (e i)) u v (pairedAction hw hN g e ∘ γ) hne hn
    (fun j => pair_over hw hN h g e (γ j) _ _ (ht j)) ho hs
    (pairedAction hw hN g e ∘ δ) w hl T π τ y z hy hz
  rw [he] at hσ
  obtain ⟨α,rfl⟩ := hσ
  exact ⟨α,hσ'⟩

end RPH.LabelTransport

