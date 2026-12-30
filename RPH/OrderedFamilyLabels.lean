module

public import RPH.OrderedFamilyCharts
public import RPH.OrderedFibre

@[expose] public section


/-! The fibres of the algebraic covers over a point of the complex
line agree with the labellings used in path lifting. -/
noncomputable section
open Polynomial
namespace RPH.Ordered.Family
open RationalCover (Base Regular values fiber_ext)
variable {s N : ℕ} {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
  {P : R[X]} {ρ : Rˣ} {φ : R →+* ℂ} {x : Fin s → A} {F : Rule R s}
  {p q : ℂ[X]} {V : Finset ℂ} {t : Base V}

structure LinePoint (P : R[X]) (s : ℕ) (φ : R →+* ℂ) (p q : ℂ[X])
    {V : Finset ℂ} (t : Base V) : Prop where
  regular : Regular p q V s
  monic : (P.map φ).Monic
  degree : (P.map φ).natDegree = s
  separable : (P.map φ).Separable
  roots : ∀ z, (P.map φ).eval z = 0 ↔ (p - C t.val * q).eval z = 0

abbrev Labels (p q : ℂ[X]) {V : Finset ℂ} (t : Base V) (s : ℕ)
    (u : ℂ → ℂ) (D : (Fin s → ℂ) → Prop) :=
  { a : (Fin s → ℂ) × (Fin s ≃ RationalCover.Fiber p q V t) //
    D a.1 ∧ ∀ i, u (a.1 i) = values a.2 i }

theorem LinePoint.ordering (h : LinePoint P s φ p q t) (w : Fin s → ℂ) :
    Orders P s φ w ↔ ∃ e : Fin s ≃ RationalCover.Fiber p q V t, values e = w := by
  constructor
  · exact fun ho => start h.regular (Fintype.card_fin s) w _ ho h.separable
      (fun z => (h.roots z).mp)
  · rintro ⟨e,rfl⟩
    exact (finish e (Fintype.card_fin s) _ h.monic h.degree (fun z => (h.roots z).mpr)).symm

theorem LinePoint.labels (h : LinePoint P s φ p q t) (hx : Models F x)
    (u : ℂ → ℂ) (D : (Fin s → ℂ) → Prop)
    (he : ∀ z, F φ z ↔ D z ∧ Orders P s φ (u ∘ z)) :
    ∃ e : Fiber A φ ≃ Labels p q t s u D, ∀ f, (e f).val.1 = f.val ∘ x := by
  let r : Labels p q t s u D → {z // F φ z} := fun a =>
    ⟨a.val.1,(he _).mpr ⟨a.property.1,(h.ordering _).mpr
      ⟨a.val.2,funext fun i => (a.property.2 i).symm⟩⟩⟩
  have hi : Function.Injective r := by
    intro a b hab
    have heq : a.val.1 = b.val.1 := congrArg Subtype.val hab
    apply Subtype.ext
    refine Prod.ext heq (Equiv.ext fun i => fiber_ext ?_)
    exact (a.property.2 i).symm.trans ((congrArg u (congrFun heq i)).trans (b.property.2 i))
  have hs : Function.Surjective r := by
    rintro ⟨z,hz⟩
    obtain ⟨hd,ho⟩ := (he z).mp hz
    obtain ⟨e,he'⟩ := (h.ordering _).mp ho
    exact ⟨⟨(z,e),hd,fun i => (congrFun he' i).symm⟩,rfl⟩
  let j := Equiv.ofBijective r ⟨hi,hs⟩
  exact ⟨(hx.fiber φ).trans j.symm,fun f => congrArg Subtype.val (j.apply_symm_apply (hx.fiber φ f))⟩

theorem free_labels (h : LinePoint P s φ p q t) (hx : Models (Free P s N) x) :
    ∃ e : Fiber A φ ≃ Labels p q t s (fun z => z ^ N) (fun _ => True),
      ∀ f, (e f).val.1 = f.val ∘ x :=
  h.labels hx _ _ (fun _ => ⟨fun h => ⟨trivial,h⟩,fun h => h.2⟩)

theorem product_labels (h : LinePoint P s φ p q t) (hx : Models (Product P s N ρ) x) :
    ∃ e : Fiber A φ ≃ Labels p q t s (fun z => z ^ N) (fun z => ∏ i, z i = φ ρ.val),
      ∀ f, (e f).val.1 = f.val ∘ x :=
  h.labels hx _ _ (fun _ => and_comm)

theorem pair_labels (hn : 0 < N) (h : LinePoint P s φ p q t) (hx : Models (Pair P s N) x) :
    ∃ e : Fiber A φ ≃ Labels p q t s (fun z => z ^ N + (z ^ N)⁻¹) (fun z => ∀ i, z i ≠ 0),
      ∀ f, (e f).val.1 = f.val ∘ x := by
  apply h.labels hx
  intro z
  rw [pair_iff]
  exact and_congr_left' (forall_congr' fun i => ⟨fun hi he => hi (by rw [he,zero_pow hn.ne']),
    fun hi => pow_ne_zero N hi⟩)

end RPH.Ordered.Family
