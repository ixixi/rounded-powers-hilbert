module

public import RPH.RootGeometry
public import Mathlib.RingTheory.TensorProduct.Nontrivial
public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public section


/-! Descent of a trivialization given descent of its sections and a
module retraction on the scalar extension. No inverse map is assumed
over the smaller ring. -/
noncomputable section
open scoped Classical TensorProduct
namespace RPH.Splitting
variable {R B S T ι : Type} [CommRing R] [CommRing B] [Algebra R B]
    [CommRing S] [CommRing T]

def Trivial (B : Type) [CommRing B] [Algebra R B] (j : R →+* S) (ι : Type) : Prop :=
  let _ := j.toAlgebra
  Nonempty ((S ⊗[R] B) ≃ₐ[S] (ι → S))

theorem trivial_comp (j : R →+* S) (k : S →+* T)
    (h : let _ := j.toAlgebra; Trivial (S ⊗[R] B) k ι) :
    Trivial B (k.comp j) ι := by
  let _ := j.toAlgebra
  let _ := k.toAlgebra
  let _ := (k.comp j).toAlgebra
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨e⟩ := h
  exact ⟨(Algebra.TensorProduct.cancelBaseChange R S T T B).symm.trans e⟩

theorem trivial_nonempty (j : R →+* S) (hj : Function.Injective j)
    (hb : Function.Injective (algebraMap R B)) [IsDomain S] [IsDomain B]
    (h : Trivial B j ι) : Nonempty ι := by
  let _ := j.toAlgebra
  have := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain R S B hj hb
  obtain ⟨e⟩ := h
  by_contra! he
  exact zero_ne_one (e.injective (Subsingleton.elim _ _))

theorem trivial_section (j : R →+* S) (h : Trivial B j ι) (i : ι) :
    ∃ f : B →+* S, f.comp (algebraMap R B) = j := by
  let _ := j.toAlgebra
  obtain ⟨e⟩ := h
  let g := (AlgHom.liftEquiv R S B (ι → S)).symm e.toAlgHom
  exact ⟨(Pi.evalRingHom (fun _ : ι => S) i).comp g.toRingHom,
    RingHom.ext fun x => congrFun (g.commutes x) i⟩

section
variable [Algebra R S] [Algebra R T]

theorem descend_equiv (j : S →ₐ[R] T) (p : T →ₗ[R] S)
    (hp : ∀ a, p (j a) = a) (hm : ∀ a b, p (j a * b) = a * p b)
    (e : (T ⊗[R] B) ≃ₐ[T] (ι → T))
    (f : B →ₐ[R] (ι → S)) (hf : ∀ b i, j (f b i) = e (1 ⊗ₜ[R] b) i) :
    Nonempty ((S ⊗[R] B) ≃ₐ[S] (ι → S)) := by
  let L := AlgHom.liftEquiv R S B (ι → S) f
  let J := j.toLinearMap.rTensor B
  let P := p.rTensor B
  have h₁ (x : S ⊗[R] B) : P (J x) = x := by
    induction x using TensorProduct.inductionOn with
    | tmul a b => simp [P,J,hp]
    | add x y hx hy => rw [map_add,map_add,hx,hy]
  have he (a : T) (b : B) (i : ι) : e (a ⊗ₜ[R] b) i = a * j (f b i) := by
    rw [hf]
    have hh : e (a ⊗ₜ[R] b) = a • e (1 ⊗ₜ[R] b) := by
      rw [← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    exact congrFun hh i
  have h₂ (x : S ⊗[R] B) (i : ι) : e (J x) i = j (L x i) := by
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      rw [show J (a ⊗ₜ[R] b) = j a ⊗ₜ[R] b from rfl,he]
      change _ = j (a * f b i)
      rw [map_mul]
    | add x y hx hy => simp only [map_add,Pi.add_apply,hx,hy]
  have h₃ (x : T ⊗[R] B) (i : ι) : L (P x) i = p (e x i) := by
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      rw [he,mul_comm,hm,mul_comm]
      rfl
    | add x y hx hy => simp only [map_add,Pi.add_apply,hx,hy]
  refine ⟨AlgEquiv.ofBijective L ⟨?_,?_⟩⟩
  · intro x y hxy
    apply (Function.LeftInverse.injective h₁)
    apply e.injective
    funext i
    rw [h₂,h₂,hxy]
  · intro y
    obtain ⟨x,hx⟩ := e.surjective (j ∘ y)
    exact ⟨P x,funext fun i => by rw [h₃,hx,Function.comp_apply,hp]⟩

theorem descend_tensor (j : S →ₐ[R] T) (p : T →ₗ[R] S)
    (hp : ∀ a, p (j a) = a) (hm : ∀ a b, p (j a * b) = a * p b)
    (e : (T ⊗[R] B) ≃ₐ[T] (ι → T))
    (hs : ∀ g : B →ₐ[R] T, ∀ b, g b ∈ j.range) :
    Nonempty ((S ⊗[R] B) ≃ₐ[S] (ι → S)) := by
  let g := (AlgHom.liftEquiv R T B (ι → T)).symm e.toAlgHom
  have hh (b : B) (i : ι) : ∃ a, j a = g b i :=
    hs ((Pi.evalAlgHom R (fun _ : ι => T) i).comp g) b
  choose a ha using hh
  have hj : Function.Injective j := Function.LeftInverse.injective hp
  let f : B →ₐ[R] (ι → S) := {
    toFun := a
    map_zero' := funext fun i => hj (by simp [ha])
    map_one' := funext fun i => hj (by simp [ha])
    map_add' := fun x y => funext fun i => hj (by simp [ha])
    map_mul' := fun x y => funext fun i => hj (by simp [ha])
    commutes' := fun x => funext fun i => hj (by
      change j (a (algebraMap R B x) i) = j (algebraMap R S x)
      rw [ha,AlgHom.commutes,AlgHom.commutes]; rfl)
  }
  exact descend_equiv j p hp hm e f ha

end
end RPH.Splitting
