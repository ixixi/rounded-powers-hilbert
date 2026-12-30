module

public import RPH.OrderedFamilyTail

@[expose] public section


/-! Natural coordinate operations on the covers act on the representing
algebra by substitution. Over a field one can also use roots of unity in
the field of the fibre, whether or not they descend to the base. -/
noncomputable section
open Polynomial
namespace RPH.Ordered.Family
variable {s N : ℕ} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] {F : Rule R s} {x : Fin s → A} {p : R[X]} {ρ : Rˣ}

structure Motion (F : Rule R s) where
  move : ∀ {B : Type} [CommRing B], (R →+* B) → (Fin s → B) → Fin s → B
  valid : ∀ {B : Type} [CommRing B] {φ : R →+* B} {z}, F φ z → F φ (move φ z)
  natural : ∀ {B C : Type} [CommRing B] [CommRing C] (φ : R →+* B) (ψ : B →+* C)
    {z}, F φ z → ψ ∘ move φ z = move (ψ.comp φ) (ψ ∘ z)

def Motion.Inverts (m n : Motion F) : Prop :=
  ∀ {B : Type} [CommRing B] {φ : R →+* B} {z}, F φ z → m.move φ (n.move φ z) = z

theorem Models.substitution (hx : Models F x) {m n : Motion F}
    (h : m.Inverts n) (h' : n.Inverts m) :
    ∃ e : A ≃ₐ[R] A, ∀ (B : Type) [CommRing B] (φ : R →+* B) (f : Fiber A φ),
      f.val ∘ e ∘ x = m.move φ (f.val ∘ x) := by
  obtain ⟨u,hu⟩ := (hx.lift A _ (m.valid hx.base)).exists
  obtain ⟨v,hv⟩ := (hx.lift A _ (n.valid hx.base)).exists
  have inv (m n : Motion F) (h : m.Inverts n) (u v : A →ₐ[R] A)
      (hu : ∀ i, u (x i) = m.move (algebraMap R A) x i)
      (hv : ∀ i, v (x i) = n.move (algebraMap R A) x i) :
      v.comp u = AlgHom.id R A := by
    apply hx.ext
    intro i
    have e := m.natural (algebraMap R A) v.toRingHom hx.base
    rw [show v.toRingHom.comp (algebraMap R A) = algebraMap R A from RingHom.ext v.commutes,
      show v.toRingHom ∘ x = n.move (algebraMap R A) x from funext hv,h hx.base] at e
    rw [AlgHom.comp_apply,hu]
    exact congrFun e i
  let e := AlgEquiv.ofAlgHom u v (inv n m h' v u hv hu) (inv m n h u v hu hv)
  refine ⟨e,fun B _ φ f => ?_⟩
  have he : e ∘ x = m.move (algebraMap R A) x := funext hu
  rw [he,m.natural _ f.val hx.base,f.property]

def Models.transport (hx : Models F x) (φ : R →+* B) (e : Equiv.Perm (Fin s → B))
    (he : ∀ y, F φ y ↔ F φ (e y)) : Equiv.Perm (Fiber A φ) :=
  (hx.fiber φ).symm.permCongr (e.subtypeEquiv he)

theorem Models.transport_apply (hx : Models F x) (φ : R →+* B) (e : Equiv.Perm (Fin s → B))
    (he : ∀ y, F φ y ↔ F φ (e y)) (f : Fiber A φ) :
    (hx.transport φ e he f).val ∘ x = e (f.val ∘ x) := by
  rw [← hx.fiber_apply,← hx.fiber_apply]
  change (hx.fiber φ ((hx.fiber φ).symm _)).val = _
  rw [Equiv.apply_symm_apply]
  rfl

def Symmetric (F : Rule R s) : Prop :=
  ∀ {B : Type} [CommRing B] {φ : R →+* B} {z} (τ : Equiv.Perm (Fin s)), F φ z → F φ (z ∘ τ)

def Symmetric.reorder (h : Symmetric F) (τ : Equiv.Perm (Fin s)) : Motion F where
  move _ z := z ∘ τ
  valid := h τ
  natural _ _ _ _ := rfl

theorem Symmetric.inverts (h : Symmetric F) (τ : Equiv.Perm (Fin s)) :
    (h.reorder τ).Inverts (h.reorder τ.symm) := by
  intro B _ φ z _
  funext i
  simp [reorder]

theorem Symmetric.aut (h : Symmetric F) (hx : Models F x) (τ : Equiv.Perm (Fin s)) :
    ∃ e : A ≃ₐ[R] A, ∀ i, e (x i) = x (τ i) := by
  obtain ⟨e,he⟩ := hx.substitution (h.inverts τ) (h.inverts τ.symm)
  exact ⟨e,congrFun (he A (algebraMap R A) ⟨RingHom.id A,rfl⟩)⟩

theorem orders_symmetric : Symmetric (Orders p s) := by
  intro B _ φ z τ h
  exact h.trans (Equiv.prod_comp τ (fun i => X - C (z i))).symm

theorem free_symmetric : Symmetric (Free p s N) :=
  fun {_} [_] {_} {z} τ h => orders_symmetric (z := fun i => z i ^ N) τ h

theorem product_symmetric : Symmetric (Product p s N ρ) := by
  rintro B _ φ z τ ⟨h,h'⟩
  exact ⟨free_symmetric τ h,(Equiv.prod_comp τ z).trans h'⟩

theorem pair_symmetric : Symmetric (Pair p s N) := by
  rintro B _ φ z τ ⟨w,hw,h⟩
  exact ⟨_,orders_symmetric τ hw,fun i => h (τ i)⟩

end RPH.Ordered.Family
