module

public import RPH.OrderedOpen

@[expose] public section


/-! Universal properties of the affine pullbacks. -/
noncomputable section
open scoped TensorProduct
namespace RPH.Ordered.Geometric
variable {V W A B C D E : Type} [CommRing V] [CommRing W] [CommRing A] [CommRing B]
    [CommRing C] [CommRing D] [CommRing E]

structure Square (i : V →+* A) (j : V →+* B) (u : A →+* C) (v : B →+* C) : Prop where
  comm : u.comp i = v.comp j
  lift : ∀ {Z : Type} [CommRing Z] (f : A →+* Z) (g : B →+* Z), f.comp i = g.comp j →
    ∃ h : C →+* Z, h.comp u = f ∧ h.comp v = g
  ext : ∀ {Z : Type} [CommRing Z] {f g : C →+* Z},
    f.comp u = g.comp u → f.comp v = g.comp v → f = g

variable {i : V →+* A} {j : V →+* B} {u : A →+* C} {v : B →+* C}

theorem Square.paste (h : Square i j u v) {k : B →+* D} {w : C →+* E} {a : D →+* E}
    (g : Square v k w a) : Square i (k.comp j) (w.comp u) a := by
  constructor
  · rw [RingHom.comp_assoc,h.comm,← RingHom.comp_assoc,g.comm,RingHom.comp_assoc]
  · intro Z _ f t e
    obtain ⟨l,h1,h2⟩ := h.lift f (t.comp k) e
    obtain ⟨z,ha,hb⟩ := g.lift l t h2
    exact ⟨z,by rw [← RingHom.comp_assoc,ha,h1],hb⟩
  intro Z _ f t h1 h2
  apply g.ext _ h2
  apply h.ext h1
  rw [RingHom.comp_assoc,RingHom.comp_assoc,g.comm,← RingHom.comp_assoc,h2]
  rfl

theorem Square.changeBase {m : V →+* W} {a : W →+* A} (h : Square (a.comp m) j u v)
    {k : W →+* D} {l : B →+* D} (d : Square m j k l) :
    ∃ b : D →+* C, b.comp k = u.comp a ∧ b.comp l = v ∧ Square a k u b := by
  obtain ⟨b,h1,h2⟩ := d.lift (u.comp a) v h.comm
  refine ⟨b,h1,h2,h1.symm,?_,?_⟩
  · intro Z _ f g e
    obtain ⟨t,ht,he⟩ := h.lift f (g.comp l) (by
      rw [← RingHom.comp_assoc,e,RingHom.comp_assoc,d.comm];rfl)
    refine ⟨t,ht,d.ext ?_ ?_⟩
    · rw [RingHom.comp_assoc,h1,← RingHom.comp_assoc,ht,e]
    · rw [RingHom.comp_assoc,h2,he]
  intro Z _ f g e he
  apply h.ext e
  rw [← h2,← RingHom.comp_assoc,he]
  rfl

theorem localized (j : V →+* B) (r : V) (D C : Type) [CommRing D] [CommRing C]
    [Algebra V D] [IsLocalization.Away r D] [Algebra B C] [IsLocalization.Away (j r) C] :
    ∃ b : D →+* C, Square j (algebraMap V D) (algebraMap B C) b := by
  let u := algebraMap B C
  let v := algebraMap V D
  have hu : IsUnit ((u.comp j) r) := IsLocalization.Away.algebraMap_isUnit (j r)
  let b : D →+* C := IsLocalization.Away.lift r hu
  have he : b.comp v = u.comp j := RingHom.ext (IsLocalization.Away.lift_eq r hu)
  refine ⟨b,he.symm,?_,fun h _ => IsLocalization.ringHom_ext (Submonoid.powers (j r)) h⟩
  intro Z _ f g e
  have hf : IsUnit (f (j r)) := by
    change IsUnit ((f.comp j) r)
    rw [e]
    exact (IsLocalization.Away.algebraMap_isUnit r (S := D)).map g
  let z : C →+* Z := IsLocalization.Away.lift (j r) hf
  have hz : z.comp u = f := RingHom.ext (IsLocalization.Away.lift_eq (j r) hf)
  refine ⟨z,hz,IsLocalization.ringHom_ext (Submonoid.powers r) ?_⟩
  change (z.comp b).comp v = g.comp v
  rw [RingHom.comp_assoc,he,← RingHom.comp_assoc,hz]
  exact e

theorem tensor (V A B : Type) [CommRing V] [CommRing A] [CommRing B] [Algebra V A]
    [Algebra V B] : Square (algebraMap V A) (algebraMap V B)
      (algebraMap A (A ⊗[V] B)) Algebra.TensorProduct.includeRight.toRingHom := by
  constructor
  · exact RingHom.ext fun r => ((Algebra.TensorProduct.includeLeft (S := V)).commutes r).trans
      (Algebra.TensorProduct.includeRight.commutes r).symm
  · intro Z _ f g h
    let _ := (f.comp (algebraMap V A)).toAlgebra
    let t : A →ₐ[V] Z := ⟨f,fun _ => rfl⟩
    let s : B →ₐ[V] Z := ⟨g,fun r => DFunLike.congr_fun h.symm r⟩
    let l := Algebra.TensorProduct.lift t s (fun _ _ => Commute.all _ _)
    refine ⟨l.toRingHom,RingHom.ext fun a => ?_,RingHom.ext fun b => ?_⟩
    · change l (a ⊗ₜ[V] 1) = t a
      unfold l
      rw [Algebra.TensorProduct.lift_tmul,map_one,mul_one]
    · change l (1 ⊗ₜ[V] b) = s b
      unfold l
      rw [Algebra.TensorProduct.lift_tmul,map_one,one_mul]
  intro Z _ f g ha hb
  exact Algebra.TensorProduct.ringHom_ext ha hb

end RPH.Ordered.Geometric
