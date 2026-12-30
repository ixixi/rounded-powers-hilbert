module

public import RPH.FreeClosureProductOps

@[expose] public section


/-! Pure exchanges and one change of lift against the last coordinate
suffice for transitivity at every prescribed product. -/
noncomputable section
open scoped Classical
open Finset
namespace RPH.FreeClosure
variable {s d N : ℕ} {K : Type} [Field K] [Algebra ℂ K]

theorem pure_swap {B : Type} (ρ : ℂˣ) (H : (Index s → Kˣ) → B)
    (h : ∀ y : Index s → Kˣ, (∏ k, y k = cunit _ ρ) →
      ∀ (i j : Index s), i ≠ j → ∀ a : ℂˣ, a ^ N = 1 → H (twist a i j y) = H y)
    (y : Index s → Kˣ) (hy : ∏ k, y k = cunit _ ρ) (π : Equiv.Perm (Index s)) :
    H (y ∘ π) = H y := by
  refine perm_action H (fun z => ∏ k, z k = cunit _ ρ) ?_ ?_ y hy π
  · intro z hz τ
    exact (Equiv.prod_comp τ z).trans hz
  · intro z hz i j hij
    have he : twist 1 i j z = z ∘ Equiv.swap i j := by
      funext k
      simp [twist]
    rw [← he]
    exact h z hz i j hij 1 (one_pow N)

theorem one_lift {B : Type} (hn : 0 < N) (ρ : ℂˣ) (G : (Fin s → Kˣ) → B)
    (h : ∀ y : Index s → Kˣ, (∏ k, y k = cunit _ ρ) →
      ∀ (i j : Index s), i ≠ j → ∀ a : ℂˣ, a ^ N = 1 →
        G (twist a i j y ∘ Sum.inl) = G (y ∘ Sum.inl))
    (y : Fin s → Kˣ) (k : Fin s) (u : Kˣ) (hu : u ^ N = y k ^ N) :
    G (Function.update y k u) = G y := by
  obtain ⟨a,ha,rfl⟩ := phase hn hu
  let i : Index s := .inl k
  let j : Index s := .inr ()
  let v := fill ρ y
  let π := Equiv.swap i j
  have hij : i ≠ j := by simp [i,j]
  have hv : ∏ k, v k = cunit _ ρ := fill_product _ _
  have hp : ∏ k, (v ∘ π) k = cunit _ ρ := (Equiv.prod_comp π v).trans hv
  have he : twist a i j (v ∘ π) ∘ Sum.inl = Function.update y k (cunit K a * y k) := by
    funext l
    by_cases hk : l = k <;> simp [twist,π,i,j,v,fill,hk]
  rw [← he,h _ hp _ _ hij a ha]
  exact pure_swap ρ (fun z => G (z ∘ Sum.inl)) h v hv π

theorem product_choice {B : Type} (hn : 0 < N) (ρ : ℂˣ) (G : (Fin s → Kˣ) → B)
    (h : ∀ y : Index s → Kˣ, (∏ k, y k = cunit _ ρ) →
      ∀ (i j : Index s), i ≠ j → ∀ a : ℂˣ, a ^ N = 1 →
        G (twist a i j y ∘ Sum.inl) = G (y ∘ Sum.inl))
    (x y : Fin s → Kˣ) (π : Equiv.Perm (Index s))
    (he : ∀ k, powered N (fill ρ x) k = powered N (fill ρ y) (π k)) :
    G x = G y := by
  have hxy : G x = G ((fill ρ y ∘ π) ∘ Sum.inl) :=
    single_action G (fun a => a ^ N) (one_lift hn ρ G h) _ _ fun i => Units.ext (he (.inl i))
  exact hxy.trans (pure_swap ρ (fun z => G (z ∘ Sum.inl)) h _ (fill_product ρ y) π)

end RPH.FreeClosure
