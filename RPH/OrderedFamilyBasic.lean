module

public import RPH.OrderedLocus
public import RPH.OrderedComponent

@[expose] public section


/-! Coordinate descriptions of the ordered covers.  The coefficient map is
part of the functor of points, also when the target ring is not a field. -/
noncomputable section
namespace RPH.Ordered.Family
variable {s : ℕ} {R A T B : Type} [CommRing R] [CommRing A] [CommRing T] [CommRing B]
  [Algebra R A]

abbrev Rule (R : Type) [CommRing R] (s : ℕ) :=
  ∀ {B : Type} [CommRing B], (R →+* B) → (Fin s → B) → Prop

abbrev Relation (s : ℕ) :=
  ∀ {B : Type} [CommRing B], (Fin s → B) → (Fin s → B) → Prop

structure Models (F : Rule R s) (x : Fin s → A) : Prop where
  points : ∀ (B : Type) [CommRing B] [Algebra R B] (f : A →ₐ[R] B),
    F (algebraMap R B) (f ∘ x)
  lift : ∀ (B : Type) [CommRing B] [Algebra R B] (z : Fin s → B), F (algebraMap R B) z →
    ∃! f : A →ₐ[R] B, ∀ i, f (x i) = z i

def follows (F : Rule R s) (Q : Relation s) : Rule R s :=
  fun φ y => ∃ x, F φ x ∧ Q x y

def over (Q : Relation s) (x : Fin s → A) : Rule A s :=
  fun φ y => Q (φ ∘ x) y

variable {F G : Rule R s} {Q : Relation s} {x : Fin s → A} {y : Fin s → T}

theorem Models.base (hx : Models F x) : F (algebraMap R A) x :=
  hx.points A (AlgHom.id R A)

theorem Models.congr (hx : Models F x)
    (he : ∀ (B : Type) [CommRing B] (φ : R →+* B) (w : Fin s → B), F φ w ↔ G φ w) :
    Models G x :=
  ⟨fun B _ _ f => (he B _ _).mp (hx.points B f),
   fun B _ _ z h => hx.lift B z ((he B _ z).mpr h)⟩

theorem Models.ext (hx : Models F x) [Algebra R B] {f g : A →ₐ[R] B}
    (h : ∀ i, f (x i) = g (x i)) : f = g :=
  (hx.lift B (g ∘ x) (hx.points B g)).unique h (fun _ => rfl)

abbrev Fiber (A : Type) [CommRing A] [Algebra R A] (φ : R →+* B) :=
  { f : A →+* B // f.comp (algebraMap R A) = φ }

def Models.fiber (hx : Models F x) (φ : R →+* B) :
    Fiber A φ ≃ { z : Fin s → B // F φ z } := by
  let _ := φ.toAlgebra
  let e : Fiber A φ ≃ (A →ₐ[R] B) :=
    ⟨fun f => ⟨f.val, fun r => DFunLike.congr_fun f.property r⟩,
      fun f => ⟨f.toRingHom, RingHom.ext f.commutes⟩, fun _ => rfl, fun _ => rfl⟩
  apply e.trans
  apply Equiv.ofBijective (fun f => ⟨f ∘ x, hx.points B f⟩)
  constructor
  · intro f g h
    exact hx.ext (congrFun (congrArg Subtype.val h))
  · rintro ⟨w,hw⟩
    obtain ⟨f,hf,_⟩ := hx.lift B w hw
    exact ⟨f,Subtype.ext (funext hf)⟩

theorem Models.fiber_apply (hx : Models F x) (φ : R →+* B) (f : Fiber A φ) :
    (hx.fiber φ f).val = f.val ∘ x := rfl

variable [Algebra A T] [Algebra R T] [IsScalarTower R A T]

theorem Models.inner (hy : Models (over Q x) y) [Algebra R B] (f : T →ₐ[R] B) :
    Q ((f.comp (IsScalarTower.toAlgHom R A T)) ∘ x) (f ∘ y) := by
  let _ := (f.comp (IsScalarTower.toAlgHom R A T)).toRingHom.toAlgebra
  let v : T →ₐ[A] B := ⟨f.toRingHom,fun r => rfl⟩
  exact hy.points B v

theorem Models.compose (hx : Models F x) (hy : Models (over Q x) y)
    (hu : ∀ (B : Type) [CommRing B] (u v z : Fin s → B), Q u z → Q v z → u = v) :
    Models (follows F Q) y := by
  constructor
  · intro B _ _ f
    exact ⟨_,hx.points B (f.comp (IsScalarTower.toAlgHom R A T)),hy.inner f⟩
  rintro B _ _ w ⟨z,hz,hQ⟩
  obtain ⟨g,hg,hg'⟩ := hx.lift B z hz
  let _ := g.toRingHom.toAlgebra
  have ht : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq (fun r => (g.commutes r).symm)
  have eh : algebraMap A B ∘ x = z := funext hg
  obtain ⟨f,hf,hf'⟩ := hy.lift B w (by unfold over; rw [eh]; exact hQ)
  refine ⟨f.restrictScalars R,hf,?_⟩
  intro u h
  have e : u.comp (IsScalarTower.toAlgHom R A T) = g := by
    apply hg'
    have eq := hy.inner u
    rw [show u ∘ y = w from funext h] at eq
    exact congrFun (hu B _ _ _ eq hQ)
  let v : T →ₐ[A] B := ⟨u.toRingHom,fun r => DFunLike.congr_fun e r⟩
  exact congrArg (AlgHom.restrictScalars R) (hf' v h)

end RPH.Ordered.Family
