module

public import RPH.OrderedFamilyOrbit

@[expose] public section


/-! Realization on the fibres of the representing algebras. Each formula
for the coordinate change holds at every point of the fibre. -/
noncomputable section
open Polynomial
namespace RPH.Ordered.Family
variable {s N : ℕ} {R A K : Type} [CommRing R] [CommRing A] [Algebra R A] [Field K]
  {p : R[X]} {ρ : Rˣ} {φ : R →+* K} {x : Fin s → A} {F : Rule R s}

def Connects (x : Fin s → A) (f g : Fiber A φ) (e : (Fin s → K) → (Fin s → K)) : Prop :=
  ∃ σ : Equiv.Perm (Fiber A φ), σ f = g ∧ ∀ u : Fiber A φ, (σ u).val ∘ x = e (u.val ∘ x)

theorem Models.connects (hx : Models F x) {f g : Fiber A φ}
    (e : Equiv.Perm (Fin s → K)) (hf : ∀ y, F φ y → F φ (e y))
    (hb : ∀ y, F φ y → F φ (e.symm y))
    (h : g.val ∘ x = e (f.val ∘ x)) : Connects x f g e := by
  have he : ∀ y, F φ y ↔ F φ (e y) :=
    fun y => ⟨hf y,fun H => by simpa only [Equiv.symm_apply_apply] using hb (e y) H⟩
  refine ⟨hx.transport φ e he,?_,hx.transport_apply φ e he⟩
  apply (hx.fiber φ).injective
  apply Subtype.ext
  rw [hx.fiber_apply,hx.fiber_apply,hx.transport_apply,h]

def indices (τ : Equiv.Perm (Fin s)) : Equiv.Perm (Fin s → K) where
  toFun z := z ∘ τ
  invFun z := z ∘ τ.symm
  left_inv z := by funext i; simp
  right_inv z := by funext i; simp

def scalars {a : Fin s → K} (ha : ∀ i, a i ≠ 0) : Equiv.Perm (Fin s → K) where
  toFun z := a * z
  invFun z := a⁻¹ * z
  left_inv z := by funext i; exact inv_mul_cancel_left₀ (ha i) _
  right_inv z := by funext i; exact mul_inv_cancel_left₀ (ha i) _

theorem scalar_nonzero {a : Fin s → K} (hn : 0 < N) (ha : ∀ i, a i ^ N = 1) (i) :
    a i ≠ 0 := fun h => zero_ne_one ((zero_pow hn.ne').symm.trans (h ▸ ha i))

theorem scalar_inv {a : Fin s → K} (ha : ∀ i, a i ^ N = 1) (i) : a⁻¹ i ^ N = 1 := by
  rw [Pi.inv_apply,inv_pow,ha,inv_one]

def flips (b : Fin s → Bool) : Equiv.Perm (Fin s → K) where
  toFun := reflect b
  invFun := reflect b
  left_inv z := by funext i; simp only [reflect,Ring.inverse_eq_inv]; split <;> simp
  right_inv z := by funext i; simp only [reflect,Ring.inverse_eq_inv]; split <;> simp

theorem perm_of_scale (hx : Models F x) (f g : Fiber A φ)
    (h : Symmetric F) {τ : Equiv.Perm (Fin s)} {a : Fin s → K} (ha : ∀ i, a i ≠ 0)
    (hs : ∀ y, F φ y → F φ (a * y)) (hi : ∀ y, F φ y → F φ (a⁻¹ * y))
    (hg : g.val ∘ x = a * ((f.val ∘ x) ∘ τ)) : Connects x f g (fun z => a * (z ∘ τ)) := by
  let e := (indices τ).trans (scalars ha)
  exact hx.connects (f := f) (g := g) e (fun _ hy => hs _ (h τ hy))
    (fun _ hy => h τ.symm (hi _ hy)) hg

theorem free_perm (hs : p.Separable) (hc : IsUnit (p.eval 0)) (hn : 0 < N)
    (hx : Models (Free p s N) x) (f g : Fiber A φ) :
    ∃ (τ : Equiv.Perm (Fin s)) (a : Fin s → K),
      (∀ i, a i ^ N = 1) ∧ Connects x f g (fun z => a * (z ∘ τ)) := by
  obtain ⟨τ,a,ha,h⟩ := free_orbit hs hc hn (hx.fiber φ f).property (hx.fiber φ g).property
  exact ⟨τ,a,ha,perm_of_scale hx f g free_symmetric (τ := τ) (scalar_nonzero hn ha)
    (fun _ hy => free_scale hy ha) (fun _ hy => free_scale hy (scalar_inv ha)) h⟩

theorem product_perm (hs : p.Separable) (hn : 0 < N)
    (hx : Models (Product p s N ρ) x) (f g : Fiber A φ) :
    ∃ (τ : Equiv.Perm (Fin s)) (a : Fin s → K), (∀ i, a i ^ N = 1) ∧
      (∏ i, a i = 1) ∧ Connects x f g (fun z => a * (z ∘ τ)) := by
  obtain ⟨τ,a,ha,h1,h⟩ := product_orbit hs (hx.fiber φ f).property (hx.fiber φ g).property
  have hi : ∏ i, a⁻¹ i = 1 := by simp only [Pi.inv_apply,Finset.prod_inv_distrib,h1,inv_one]
  exact ⟨τ,a,ha,h1,perm_of_scale hx f g product_symmetric (τ := τ) (scalar_nonzero hn ha)
    (fun _ hy => product_scale hy ha h1) (fun _ hy => product_scale hy (scalar_inv ha) hi) h⟩

theorem pair_perm (hs : p.Separable) (hn : 0 < N)
    (hx : Models (Pair p s N) x) (f g : Fiber A φ) :
    ∃ (τ : Equiv.Perm (Fin s)) (b : Fin s → Bool) (a : Fin s → K), (∀ i, a i ^ N = 1) ∧
      Connects x f g (fun z => a * reflect b (z ∘ τ)) := by
  obtain ⟨τ,b,a,ha,h⟩ := pair_orbit hs hn (hx.fiber φ f).property (hx.fiber φ g).property
  let e := ((indices τ).trans (flips b)).trans (scalars (scalar_nonzero hn ha))
  exact ⟨τ,b,a,ha,hx.connects e
    (fun _ hy => pair_scale (pair_reflect hn b (pair_symmetric τ hy)) ha)
    (fun _ hy => pair_symmetric τ.symm (pair_reflect hn b (pair_scale hy (scalar_inv ha)))) h⟩

end RPH.Ordered.Family
