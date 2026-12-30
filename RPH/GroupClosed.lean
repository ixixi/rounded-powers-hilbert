module

public import RPH.GroupWeights

@[expose] public section


/-! An orbit recognized by polynomial tests cannot change along a path
of ordered fibres. Its complement is a finite union of closed tests. -/
noncomputable section
open Polynomial RPH.Ordering RPH.Labels
open scoped Classical
namespace RPH.GroupComparison
variable {S α : Type} [TopologicalSpace S]

theorem closed_test [Fintype α] (b : α → Points ℂ[X] (RatFunc ℂ))
    (x : S → ℂ) (hx : Continuous x) (y : S → α → ℂ)
    (hy : ∀ i, Continuous fun s => y s i) :
    IsClosed {s | test b (evalRingHom (x s)) (y s)} := by
  unfold test
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun t => isClosed_eq ?_ continuous_const
  have hz : Continuous fun s => (orderPoly (y s) 1).eval (t : ℂ) := by
    simp only [orderPoly,eval_finsetSum,eval_monomial,Equiv.Perm.one_apply]
    exact continuous_finsetSum _ (fun i _ => (hy i).mul continuous_const)
  let z (s) := (orderPoly (y s) 1).eval (t : ℂ)
  generalize minpoly ℂ[X] (_ : Points ℂ[X] (RatFunc ℂ)) = p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval₂_add]
    exact hp.add hq
  | monomial n a =>
    simp only [eval₂_monomial,coe_evalRingHom]
    exact (a.continuous.comp hx).mul (hz.pow _)

theorem constant_coset [PreconnectedSpace S] {A G : Type} [Group A] [Group G] [Finite G]
    (f : A →* G) (P : S → G → Prop) (hc : ∀ g, IsClosed {s | P s g})
    (hs : ∀ s, ∃ p : G, ∀ q, P s q ↔ ∃ σ, q = p * f σ)
    {x : S} (h : P x 1) (y : S) : P y 1 := by
  let U := {s | P s 1}
  have he : Uᶜ = ⋃ q : {q // q ∉ f.range}, {s | P s q.val} := by
    ext s
    obtain ⟨p,hp⟩ := hs s
    rw [Set.mem_compl_iff,Set.mem_iUnion]
    change ¬ P s 1 ↔ ∃ q : {q // q ∉ f.range}, P s q.val
    constructor
    · intro hn
      have hm : p ∉ f.range := by
        rintro ⟨a,rfl⟩
        exact hn ((hp _).mpr ⟨a⁻¹,by simp⟩)
      exact ⟨⟨p,hm⟩,(hp _).mpr ⟨1,by simp⟩⟩
    · rintro ⟨q,hq⟩ h1
      obtain ⟨a,ha⟩ := (hp _).mp h1
      obtain ⟨b,hb⟩ := (hp _).mp hq
      apply q.property
      exact ⟨a⁻¹*b,by rw [map_mul,map_inv,hb,show p = (f a)⁻¹ by
        calc p = (p * f a) * (f a)⁻¹ := by group
             _ = _ := by rw [← ha,one_mul]]⟩
  have hc' : IsClosed Uᶜ := by
    rw [he]
    exact isClosed_iUnion_of_finite fun i => hc i.val
  have hu : IsClopen U := ⟨hc _,isClosed_compl_iff.mp hc'⟩
  exact (show y ∈ U by rw [hu.eq_univ ⟨x,h⟩];trivial)

end RPH.GroupComparison
