module

public import RPH.GroupRestriction

@[expose] public section


/-! The kernels over the earlier factors contain all permutations of
the next degree. These kernels suffice for a simultaneous action. -/
noncomputable section
open Polynomial Equiv
open scoped Classical
namespace RPH.Joint
variable {K L I : Type} [Field K] [Field L]

def Isolated (d : I → ℕ) (P : I → K[X]) (r : ℕ) : Prop :=
  ∀ v : (i : I) → Perm (RootSpace (P i)), ∃ σ : Absolute K,
    (∀ i, d i < r → blocks P σ i = 1) ∧ (∀ i, d i = r → blocks P σ i = v i)

theorem isolated_of_extension (d : I → ℕ) (P : I → K[X]) (r : ℕ) (f : K →+* L)
    (hprev : ∀ i, d i < r → ((P i).map f).Splits)
    (hnew : Function.Surjective (blocks (fun i : {i // d i = r} => (P i.val).map f))) :
    Isolated d P r := by
  obtain ⟨e,he⟩ := restrict_permutations P f
  intro v
  obtain ⟨τ,hτ⟩ := hnew fun i => (e i.val).permCongr (v i.val)
  obtain ⟨σ,hσ⟩ := he τ
  refine ⟨σ,fun i hi => ?_,fun i hi => ?_⟩
  · apply (e i).permCongr.injective
    refine (hσ i).trans ((fixed_split _ (hprev i hi) τ).trans ?_)
    ext x
    simp [Equiv.permCongr_apply]
  · exact (e i).permCongr.injective ((hσ i).trans (congrFun hτ ⟨i,hi⟩))

theorem earlier_permutations (d : I → ℕ) (P : I → K[X]) {k : ℕ}
    (h : ∀ r, r ≤ k → Isolated d P r)
    (v : (i : I) → Perm (RootSpace (P i))) :
    ∃ σ : Absolute K, ∀ i, d i ≤ k → blocks P σ i = v i := by
  induction k with
  | zero =>
    obtain ⟨σ,_,hσ⟩ := h 0 le_rfl v
    exact ⟨σ,fun i hi => hσ i (Nat.eq_zero_of_le_zero hi)⟩
  | succ n ih =>
    obtain ⟨σ,hσ⟩ := ih fun r hr => h _ (Nat.le_succ_of_le hr)
    obtain ⟨τ,ht,hu⟩ := h (n+1) le_rfl (v * (blocks P σ)⁻¹)
    refine ⟨τ*σ,fun i hi => ?_⟩
    rw [map_mul,Pi.mul_apply]
    rcases hi.eq_or_lt with he|he
    · rw [hu i he,Pi.mul_apply,Pi.inv_apply,inv_mul_cancel_right]
    · rw [ht i he,one_mul,hσ i (Nat.le_of_lt_succ he)]

variable [Fintype I]

theorem direct_of_isolated (d : I → ℕ) (P : I → K[X]) {k : ℕ}
    (hd : ∀ i, 2 ≤ d i ∧ d i ≤ k) (he : ∀ i, (P i).natDegree = d i)
    (hs : ∀ i, (P i).Separable) (h : ∀ r, r ≤ k → Isolated d P r) :
    Direct d P := by
  have hb : Function.Surjective (blocks P) := by
    intro v
    obtain ⟨σ,hσ⟩ := earlier_permutations d P h v
    exact ⟨σ,funext fun i => hσ i (hd i).2⟩
  have ha : Swaps P := by
    intro i x y _
    obtain ⟨σ,hσ⟩ := hb (Pi.mulSingle i (swap x y))
    refine ⟨σ,(congrFun hσ i).trans (Pi.mulSingle_eq_same ..),fun j hj =>
      (congrFun hσ j).trans (Pi.mulSingle_eq_of_ne hj.symm _)⟩
  exact direct_of_order d P he (all_separable P ha
    (fun i => (hd i).1.trans_eq (he i).symm) hs) (product_order P d he hs hb)

end RPH.Joint
