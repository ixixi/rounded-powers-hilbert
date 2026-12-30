module

public import RPH.OrderedRoot

@[expose] public section


/-! Independent choices of one root of each monic polynomial. -/
noncomputable section
open Polynomial
namespace RPH.Ordered.Lifts
variable {s n : ℕ} {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

def Represents (a : Fin s → R[X]) (x : Fin s → A) : Prop :=
  (∀ i, aeval (x i) (a i) = 0) ∧
  ∀ (B : Type) [CommRing B] [Algebra R B] (y : Fin s → B),
    (∀ i, aeval (y i) (a i) = 0) →
      ∃! f : A →ₐ[R] B, ∀ i, f (x i) = y i

theorem step (a : Fin (s+1) → R[X]) (x : Fin s → A)
    (hx : Represents (a ∘ Fin.succ) x) :
    let p : Polynomial A := (a 0).map (algebraMap R A)
    Represents a (Matrix.vecCons (AdjoinRoot.root p) (AdjoinRoot.of p ∘ x)) := by
  intro p
  constructor
  · intro i
    induction i using Fin.cases with
    | zero =>
      change aeval (AdjoinRoot.root p) (a 0) = 0
      rw [aeval_def,IsScalarTower.algebraMap_eq R A (AdjoinRoot p),← eval₂_map]
      exact AdjoinRoot.eval₂_root p
    | succ i =>
      let j := IsScalarTower.toAlgHom R A (AdjoinRoot p)
      change aeval (j (x i)) ((a ∘ Fin.succ) i) = 0
      rw [aeval_algHom_apply,hx.1,map_zero]
  intro B _ _ y hy
  obtain ⟨f,hf,hf'⟩ := hx.2 B (y ∘ Fin.succ) (fun i => hy i.succ)
  have hp : eval₂ f.toRingHom (y 0) p = 0 := by
    have e : f.toRingHom.comp (algebraMap R A) = algebraMap R B := RingHom.ext f.commutes
    rw [show p = (a 0).map (algebraMap R A) from rfl,eval₂_map,e]
    exact hy 0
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

theorem exists_chart [Nontrivial R] (a : Fin s → R[X]) (hm : ∀ i, (a i).Monic)
    (hd : ∀ i, (a i).natDegree = n) (hn : 0 < n) :
    ∃ (B : Type) (_ : CommRing B) (_ : Nontrivial B) (_ : Algebra R B)
      (y : Fin s → B), Represents a y ∧ Nonempty (Module.Basis (Fin (n^s)) R B) ∧
        ((∀ i, (a i).Separable) → Algebra.Etale R B) := by
  induction s with
  | zero =>
    refine ⟨R,inferInstance,inferInstance,inferInstance,Fin.elim0,⟨fun i => Fin.elim0 i,?_⟩,?_,fun _ => ?_⟩
    · intro B _ _ y _
      exact ⟨Algebra.ofId R B,fun i => Fin.elim0 i, fun f _ =>
        AlgHom.ext (fun x => f.commutes x)⟩
    · rw [pow_zero]
      exact ⟨Module.Basis.singleton _ _⟩
    · infer_instance
  | succ s ih =>
    obtain ⟨B,_,_,_,x,hx,⟨b⟩,he⟩ := ih (a ∘ Fin.succ) (fun i => hm _) (fun i => hd _)
    let p : Polynomial B := (a 0).map (algebraMap R B)
    have hp : p.Monic := (hm 0).map _
    have hd' : p.natDegree = n := ((hm 0).natDegree_map _).trans (hd _)
    have : Nontrivial (AdjoinRoot p) :=
      ⟨_,_,AdjoinRoot.mk_ne_zero_of_natDegree_lt hp (g := 1) one_ne_zero
        (by rw [natDegree_one,hd']; exact hn)⟩
    refine ⟨AdjoinRoot p,inferInstance,inferInstance,inferInstance,_,step a x hx,?_,?_⟩
    · let c := AdjoinRoot.powerBasis' hp
      have e : Fintype.card (Fin (n^s) × Fin c.dim) = Fintype.card (Fin (n^(s+1))) := by
        rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,pow_succ]
        simp [c,hd']
      exact ⟨(b.smulTower c.basis).reindex (Fintype.equivOfCardEq e)⟩
    · intro hs
      have := he (fun i => hs _)
      have := root_etale hp (hs 0).map
      exact Algebra.Etale.comp R B (AdjoinRoot p)

end RPH.Ordered.Lifts
