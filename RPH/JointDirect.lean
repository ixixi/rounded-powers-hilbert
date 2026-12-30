module

public import RPH.JointSingle
public import RPH.JointImage

@[expose] public section

/-! A product theorem on the actual blocks of the specialized polynomial. -/
noncomputable section
open Polynomial Equiv RPH.Groups
open scoped Classical
namespace RPH.Joint

variable {K I : Type} [Field K] [Fintype I] {k : ℕ}

/-- The splitting field of the product gives every tuple of permutations on
the individual root sets. The final identity expresses joint linear
disjointness by the degree of the compositum. -/
structure Direct (d : I → ℕ) (P : I → K[X]) : Prop where
  degree : ∀ i, (P i).natDegree = d i
  separable : (∏ i, P i).Separable
  action : ∃ e : (∏ i, P i).Gal ≃* ((i : I) → Perm (RootSpace (P i))),
    ∀ σ, e (restrict (∏ i, P i) σ) = blocks P σ
  individual : ∀ i, (P i).Separable ∧ Full (P i)
  joint_degree : Module.finrank K (∏ i, P i).SplittingField =
    ∏ i, Module.finrank K (P i).SplittingField

theorem direct_of_order (d : I → ℕ) (P : I → K[X])
    (hd : ∀ i, (P i).natDegree = d i) (hs : (∏ i, P i).Separable)
    (hcard : Nat.card (∏ i, P i).Gal = ∏ i, (d i).factorial) : Direct d P := by
  have hsep (i) : (P i).Separable :=
    hs.of_dvd (Finset.dvd_prod_of_mem P (Finset.mem_univ i))
  obtain ⟨g,hi,hg⟩ := representation P fun i => (hsep i).ne_zero
  have hb : Function.Bijective g :=
    (Nat.bijective_iff_injective_and_card g).mpr
      ⟨hi,hcard.trans (block_card P d hd hsep).symm⟩
  have hf (i) : Full (P i) := by
    intro p
    let v : (j : I) → Perm (RootSpace (P j)) := Pi.mulSingle i p
    obtain ⟨x,hx⟩ := hb.2 v
    obtain ⟨σ,rfl⟩ := restrict_surj _ x
    rw [hg] at hx
    have h : rootAction (P i) σ = p := (congrFun hx i).trans (by simp [v])
    exact ⟨σ,fun a => congrArg Subtype.val (DFunLike.congr_fun h.symm a)⟩
  refine ⟨hd,hs,⟨MulEquiv.ofBijective g hb,hg⟩,fun i => ⟨hsep i,hf i⟩,?_⟩
  rw [← Gal.card_of_separable hs,hcard]
  exact Finset.prod_congr rfl fun i _ => by rw [factor_order _ (hsep i) (hf i),hd]

theorem Direct.order {d : I → ℕ} {P : I → K[X]} (h : Direct d P) :
    Nat.card (∏ i, P i).Gal = ∏ i, (d i).factorial := by
  obtain ⟨e,-⟩ := h.action
  exact (Nat.card_congr e.toEquiv).trans (block_card P d h.degree (fun i => (h.individual i).1))

theorem generic_direct (d : I → ℕ) (hd : ∀ i, 2 ≤ d i ∧ d i ≤ k)
    (c b : Coeff) (u : I → ℤ) (hc : ∀ i a, c (d i) a ≠ 0) (hu : Distinct d u) :
    Direct d (fun i => generic (factors d hd c b u i)) := by
  let P i := generic (factors d hd c b u i)
  have h1 (t) : 0 < d t := by have := (hd t).1; omega
  have he (i) : (P i).natDegree = d i := (generic_degree _).trans
    (factor_shape (hd i).2 (h1 i) _ _).2
  have hs (i) : (P i).Separable := sep_factor _ (h1 i) _ _ (hc i)
  have hsw : Swaps P := singles d hd c b u hc hu
  exact direct_of_order d P he (all_separable P hsw
    (fun i => (hd i).1.trans_eq (he i).symm) hs)
    (product_order P d he hs (blocks_full P hsw))

theorem generic_sep (d : I → ℕ) (hd : ∀ i, 2 ≤ d i ∧ d i ≤ k)
    (c b : Coeff) (u : I → ℤ) (hc : ∀ i a, c (d i) a ≠ 0) (hu : Distinct d u) :
    (generic (∏ i, factors d hd c b u i)).Separable := by
  rw [generic,Polynomial.map_prod]
  exact (generic_direct d hd c b u hc hu).separable

theorem direct_at (d : I → ℕ) (hd : ∀ i, 2 ≤ d i ∧ d i ≤ k)
    (c b : Coeff) (u : I → ℤ) (hc : ∀ i a, c (d i) a ≠ 0) (hu : Distinct d u)
    (z : Fin k → ℤ) (h : Preserved (∏ i, factors d hd c b u i) z) :
    Direct d (fun i => specialize (factors d hd c b u i) z) := by
  obtain ⟨-,hs,hg⟩ := h
  rw [specialize,Polynomial.map_prod] at hs
  rw [specialize,Polynomial.map_prod,generic,Polynomial.map_prod] at hg
  have he (i) : (specialize (factors d hd c b u i) z).natDegree = d i := by
    have h1 : 0 < d i := by have := (hd i).1; omega
    obtain ⟨hm,he⟩ := factor_shape (hd i).2 h1 (c (d i)) (offset (b (d i)) (u i))
    exact (hm.natDegree_map _).trans he
  exact direct_of_order d _ he hs ((same_order hg).symm.trans
    (generic_direct d hd c b u hc hu).order)

end RPH.Joint
