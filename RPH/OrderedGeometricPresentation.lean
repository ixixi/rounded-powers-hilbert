module

public import RPH.OrderedGeometricPoint
public import RPH.OrderedFamilyPerm
public import RPH.OrderedFamilyAny
public import RPH.OrderedProduct

@[expose] public section


/-! Transport of the functor of ordered lifts to the prescribed open
in the torus. The pullback ring is itself the representing algebra. -/
noncomputable section
open Polynomial
namespace RPH.Ordered.Geometric
open Family
variable {s m N : ℕ} {W A C D : Type} [CommRing W] [CommRing A] [CommRing C]
  [CommRing D] [Algebra D C]

structure Presented (a : W →+* A) (F : Rule W m) (y : Fin m → A) : Prop where
  points : ∀ {B : Type} [CommRing B] (f : A →+* B), F (f.comp a) (f ∘ y)
  lift : ∀ {B : Type} [CommRing B] (φ : W →+* B) (z : Fin m → B),
    F φ z → (∀ i, IsUnit (z i)) → ∃! f : A →+* B, f.comp a = φ ∧ f ∘ y = z

theorem Square.models {a : W →+* A} {i : W →+* D} {u : A →+* C}
    (sq : Square a i u (algebraMap D C)) {F : Rule W m} {G : Rule D m}
    {y : Fin m → A} (h : Presented a F y)
    (he : ∀ (B : Type) [CommRing B] (φ : D →+* B) z, G φ z ↔ F (φ.comp i) z)
    (hu : ∀ (B : Type) [CommRing B] (φ : D →+* B) z, G φ z → ∀ j, IsUnit (z j)) :
    Models G (u ∘ y) := by
  constructor
  · intro B _ _ f
    apply (he B _ _).mpr
    have e : f.toRingHom.comp (algebraMap D C) = algebraMap D B := RingHom.ext f.commutes
    have hf := h.points (f.toRingHom.comp u)
    rw [RingHom.comp_assoc,sq.comm,← RingHom.comp_assoc,e] at hf
    exact hf
  intro B _ _ z hz
  obtain ⟨g,⟨hg,hg'⟩,hg''⟩ := h.lift _ z ((he B _ _).mp hz) (hu B _ _ hz)
  obtain ⟨f,hf,hf'⟩ := sq.lift g (algebraMap D B) hg
  refine ⟨⟨f,DFunLike.congr_fun hf'⟩,fun l => ?_,?_⟩
  · exact (DFunLike.congr_fun hf (y l)).trans (congrFun hg' l)
  intro k hk
  have e : k.toRingHom.comp (algebraMap D C) = algebraMap D B := RingHom.ext k.commutes
  apply AlgHom.toRingHom_injective
  apply sq.ext _ (e.trans hf'.symm)
  rw [hf]
  exact hg'' _ ⟨by rw [RingHom.comp_assoc,sq.comm,← RingHom.comp_assoc,e],funext hk⟩

theorem transfer_etale {F : Rule D m} {x : Fin m → C} (h : Models F x) (hf : FiniteEtale F) :
    Algebra.Etale D C ∧ Module.Finite D C := by
  obtain ⟨B,_,_,y,hy,_,_⟩ := hf
  obtain ⟨e,_⟩ := hy.iso h
  exact ⟨Algebra.Etale.of_equiv e,Module.Finite.of_surjective e.toLinearEquiv.toLinearMap e.surjective⟩

theorem unit_lift {B : Type} [CommRing B] {p : D[X]} {φ : D →+* B} {z : Fin s → B}
    (h : Free p s N φ z) (hn : 0 < N) (hc : IsUnit (p.eval 0)) (i) : IsUnit (z i) := by
  have hu := hc.map φ
  unfold Free Orders at h
  rw [← eval_map_apply,h,eval_prod] at hu
  apply (isUnit_pow_iff hn.ne').mp
  simpa using IsUnit.prod_univ_iff.mp hu i

theorem coeff_ext {B : Type} [CommRing B] {p : (Params s ℂ)[X]}
    (hp : ∀ i : Fin s, ∃ n, p.coeff n = MvPolynomial.X i)
    {f g : Params s ℂ →+* B}
    (h : f.comp MvPolynomial.C = g.comp MvPolynomial.C) (he : p.map f = p.map g) : f = g := by
  apply MvPolynomial.ringHom_ext (DFunLike.congr_fun h)
  intro i
  obtain ⟨n,hn⟩ := hp i
  simpa only [coeff_map,hn] using congrArg (fun q : B[X] => q.coeff n) he

end RPH.Ordered.Geometric
