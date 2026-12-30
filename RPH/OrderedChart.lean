module

public import RPH.OrderedRoot

@[expose] public section


/-! Universal ordering by successive adjunction of one root and removal
of its monic factor. The universal property works over arbitrary algebras. -/
noncomputable section
open Polynomial
namespace RPH.Ordered
variable {n : ℕ} {R A S : Type} [CommRing R] [CommRing A] [Algebra R A]
  [CommRing S] [Algebra R S] {p : R[X]}

def Represents (p : R[X]) (z : Fin n → A) : Prop :=
  p.map (algebraMap R A) = ∏ i, (X - C (z i)) ∧
    ∀ (B : Type) [CommRing B] [Algebra R B] (y : Fin n → B),
    p.map (algebraMap R B) = ∏ i, (X - C (y i)) →
    ∃! f : A →ₐ[R] B, ∀ i, f (z i) = y i

def rest (p : R[X]) : (AdjoinRoot p)[X] :=
  (p.map (AdjoinRoot.of p)) /ₘ (X - C (AdjoinRoot.root p))

theorem factor (p : R[X]) :
    (X - C (AdjoinRoot.root p)) * rest p = p.map (AdjoinRoot.of p) :=
  (mul_divByMonic_eq_iff_isRoot).mpr (by rw [IsRoot.def,eval_map];exact AdjoinRoot.eval₂_root p)

theorem rest_monic (hm : p.Monic) : (rest p).Monic :=
  (monic_X_sub_C _).of_mul_monic_left (by rw [factor];exact hm.map _)

theorem rest_separable (hs : p.Separable) : (rest p).Separable :=
  (hs.map (f := AdjoinRoot.of p)).of_dvd ⟨_,(factor p).symm.trans (mul_comm _ _)⟩

theorem rest_map (g : AdjoinRoot p →ₐ[R] S) :
    (rest p).map g.toRingHom =
      p.map (algebraMap R S) /ₘ (X - C (g (AdjoinRoot.root p))) := by
  have he : g.toRingHom.comp (AdjoinRoot.of p) = algebraMap R S :=
    RingHom.ext (fun r => g.commutes r)
  rw [rest,map_divByMonic _ (monic_X_sub_C _),map_map,he,Polynomial.map_sub,map_X,map_C]
  rfl

theorem first_root (y : Fin (n+1) → S)
    (hy : p.map (algebraMap R S) = ∏ i, (X - C (y i))) :
    p.eval₂ (Algebra.ofId R S) (y 0) = 0 := by
  change p.eval₂ (algebraMap R S) _ = 0
  rw [← eval_map,hy,Fin.prod_univ_succ,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul]

variable [Algebra (AdjoinRoot p) A] [IsScalarTower R (AdjoinRoot p) A]

theorem step {z : Fin n → A} (hz : Represents (rest p) z) :
    Represents p (Matrix.vecCons (algebraMap (AdjoinRoot p) A (AdjoinRoot.root p)) z) := by
  constructor
  · have he := congrArg (Polynomial.map (algebraMap (AdjoinRoot p) A)) (factor p).symm
    rw [Polynomial.map_mul,Polynomial.map_sub,map_X,map_C,hz.1,map_map] at he
    rw [Fin.prod_univ_succ,IsScalarTower.algebraMap_eq R (AdjoinRoot p) A]
    exact he
  intro B _ _ y hy
  let g := AdjoinRoot.liftAlgHom p (Algebra.ofId R B) (y 0) (first_root y hy)
  have hg : g (AdjoinRoot.root p) = y 0 := AdjoinRoot.liftAlgHom_root _ _ _ _
  let _ := g.toRingHom.toAlgebra
  have ht : IsScalarTower R (AdjoinRoot p) B :=
    IsScalarTower.of_algebraMap_eq (fun r => (g.commutes r).symm)
  have htail : (rest p).map g.toRingHom = ∏ i : Fin n, (X - C (y i.succ)) := by
    rw [rest_map,hg,hy,Fin.prod_univ_succ,mul_divByMonic_cancel_left _ (monic_X_sub_C _)]
  obtain ⟨f,hf,hu⟩ := hz.2 B (y ∘ Fin.succ) htail
  refine ⟨f.restrictScalars R,?_,?_⟩
  · intro i
    induction i using Fin.cases with
    | zero => exact (f.commutes _).trans hg
    | succ i => exact hf i
  intro u h
  have e : u.comp (IsScalarTower.toAlgHom R (AdjoinRoot p) A) = g := by
    apply AlgHom.toRingHom_injective
    apply AdjoinRoot.ringHom_ext
    · ext r
      exact ((u.comp (IsScalarTower.toAlgHom R (AdjoinRoot p) A)).commutes r).trans
        (g.commutes r).symm
    · exact (h 0).trans hg.symm
  let v : A →ₐ[AdjoinRoot p] B := ⟨u.toRingHom,fun r => DFunLike.congr_fun e r⟩
  have ev : v = f := hu v (fun i => h i.succ)
  exact congrArg (AlgHom.restrictScalars R) ev

end RPH.Ordered
