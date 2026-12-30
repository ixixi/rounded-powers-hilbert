module

public import RPH.KummerNorm
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section


/-! The ring representing all choices of roots is finite free. -/
noncomputable section
open scoped Classical
open Polynomial
namespace RPH.Kummer
variable {s n : ℕ} {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

def Represents (a : Fin s → R) (n : ℕ) (x : Fin s → A) : Prop :=
  (∀ i, x i ^ n = algebraMap R A (a i)) ∧
  ∀ (B : Type) [CommRing B] [Algebra R B] (y : Fin s → B),
    (∀ i, y i ^ n = algebraMap R B (a i)) →
      ∃! f : A →ₐ[R] B, ∀ i, f (x i) = y i

theorem step (a : Fin (s+1) → R) (x : Fin s → A)
    (hx : Represents (a ∘ Fin.succ) n x) :
    let p : Polynomial A := X ^ n - C (algebraMap R A (a 0))
    Represents a n (Matrix.vecCons (AdjoinRoot.root p) (AdjoinRoot.of p ∘ x)) := by
  intro p
  constructor
  · intro i
    induction i using Fin.cases with
    | zero =>
      have he := AdjoinRoot.eval₂_root p
      simp only [show p = X ^ n - C (algebraMap R A (a 0)) from rfl,eval₂_sub,eval₂_pow,
        eval₂_X,eval₂_C, sub_eq_zero] at he
      exact he
    | succ i =>
      change (AdjoinRoot.of p (x i))^n = _
      rw [← map_pow,hx.1]
      rfl
  intro B _ _ y hy
  obtain ⟨f,hf,hf'⟩ := hx.2 B (y ∘ Fin.succ) (fun i => hy i.succ)
  have hp : eval₂ f.toRingHom (y 0) p = 0 := by
    simp only [p,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom,hy,AlgHom.commutes,sub_self]
  refine ⟨AdjoinRoot.liftAlgHom p f (y 0) hp,?_,?_⟩
  · intro i
    induction i using Fin.cases with
    | zero => exact AdjoinRoot.liftAlgHom_root p f (y 0) hp
    | succ i => exact (AdjoinRoot.liftAlgHom_of p f (y 0) hp (x i)).trans (hf i)
  intro g hg
  have htail : g.comp (IsScalarTower.toAlgHom R A (AdjoinRoot p)) = f :=
    hf' _ (fun i => hg i.succ)
  apply AlgHom.toRingHom_injective
  apply AdjoinRoot.ringHom_ext
  · ext b
    exact (DFunLike.congr_fun htail b).trans (AdjoinRoot.liftAlgHom_of p f (y 0) hp b).symm
  · exact (hg 0).trans (AdjoinRoot.liftAlgHom_root p f (y 0) hp).symm

theorem exists_chart [Nontrivial R] (a : Fin s → R) (hn : 0 < n) :
    ∃ (B : Type) (_ : CommRing B) (_ : Nontrivial B) (_ : Algebra R B)
      (y : Fin s → B), Represents a n y ∧ Nonempty (Module.Basis (Fin (n^s)) R B) := by
  induction s with
  | zero =>
    refine ⟨R,inferInstance,inferInstance,inferInstance,Fin.elim0,⟨fun i => Fin.elim0 i,?_⟩,?_⟩
    · intro B _ _ y _
      exact ⟨Algebra.ofId R B,fun i => Fin.elim0 i, fun f _ =>
        AlgHom.ext (fun x => f.commutes x)⟩
    · rw [pow_zero]
      exact ⟨Module.Basis.singleton _ _⟩
  | succ s ih =>
    obtain ⟨B,_,_,_,x,hx,⟨b⟩⟩ := ih (a ∘ Fin.succ)
    let p : Polynomial B := X ^ n - C (algebraMap R B (a 0))
    have hp : p.Monic := monic_X_pow_sub_C _ hn.ne'
    have hd : p.natDegree = n := natDegree_X_pow_sub_C
    have : Nontrivial (AdjoinRoot p) :=
      ⟨_,_,AdjoinRoot.mk_ne_zero_of_natDegree_lt hp (g := 1) one_ne_zero
        (by rw [natDegree_one,hd]; exact hn)⟩
    refine ⟨AdjoinRoot p,inferInstance,inferInstance,inferInstance,_,step a x hx,?_⟩
    let c := AdjoinRoot.powerBasis' hp
    have e : Fintype.card (Fin (n^s) × Fin c.dim) = Fintype.card (Fin (n^(s+1))) := by
      simp [c,hd,pow_succ]
    exact ⟨(b.smulTower c.basis).reindex (Fintype.equivOfCardEq e)⟩

theorem chart_basis [Nontrivial R] {a : Fin s → R} {x : Fin s → A}
    (hx : Represents a n x) (hn : 0 < n) :
    Nonempty (Module.Basis (Fin (n^s)) R A) := by
  obtain ⟨B,_,_,_,y,hy,⟨b⟩⟩ := exists_chart a hn
  obtain ⟨f,hf,_⟩ := hy.2 A x hx.1
  obtain ⟨g,hg,_⟩ := hx.2 B y hy.1
  have hfg : f.comp g = AlgHom.id R A :=
    (hx.2 A x hx.1).unique (fun i => by rw [AlgHom.comp_apply,hg,hf]) (fun _ => rfl)
  have hgf : g.comp f = AlgHom.id R B :=
    (hy.2 B y hy.1).unique (fun i => by rw [AlgHom.comp_apply,hf,hg]) (fun _ => rfl)
  exact ⟨b.map (AlgEquiv.ofAlgHom f g hfg hgf).toLinearEquiv⟩

end RPH.Kummer
