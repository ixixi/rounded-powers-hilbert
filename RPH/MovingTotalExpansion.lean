module

public import RPH.MovingTotalBasic

@[expose] public section


/-! Fixed forms attached to consecutive total-degree spaces. The bound
for a completing coordinate is chosen before the auxiliary degree. -/
noncomputable section
open Filter Module NumberField Height
open scoped Topology
namespace RPH.Moving.Total
variable {K E J ι V : Type} [Field K] [Field E] [Algebra K E] [Fintype J] [Fintype ι]

section Multipliers

def multiplier (K : Type) [Field K] [Algebra K E] (a : J → E) (u : ℕ)
    (i : Fin (Module.finrank K (powers K a u))) : E :=
  let := powers_finite (K := K) a u
  (Module.finBasis K (powers K a u) i).val

theorem multiplier_independent (a : J → E) (u : ℕ) :
    LinearIndependent K (multiplier K a u) := by
  let := powers_finite (K := K) a u
  exact (Module.finBasis K (powers K a u)).linearIndependent.map' (powers K a u).subtype
    (Submodule.ker_subtype _)

theorem multiplier_mem (a : J → E) (u : ℕ) (i : Fin (Module.finrank K (powers K a u))) :
    multiplier K a u i ∈ powers K a u := by
  let := powers_finite (K := K) a u
  exact (Module.finBasis K (powers K a u) i).property

theorem multiplier_spans (a : J → E) (u : ℕ) {x : E} (hx : x ∈ powers K a u) :
    x ∈ Submodule.span K (Set.range (multiplier K a u)) := by
  let := powers_finite (K := K) a u
  let b := Module.finBasis K (powers K a u)
  apply (Submodule.mem_span_range_iff_exists_fun K).mpr
  refine ⟨fun j => b.repr ⟨x,hx⟩ j, ?_⟩
  have he := congrArg (powers K a u).subtype (b.sum_repr ⟨x,hx⟩)
  rw [map_sum] at he
  simp only [map_smul] at he
  exact he

variable [AddCommGroup V] [Module K V] [Module E V] [IsScalarTower K E V]

theorem multiplied_mem (a : J → E) (u : ℕ) (b : Basis ι E V) (w : V)
    (h : ∀ i, b.repr w i ∈ Set.range a) (j : Fin (Module.finrank K (powers K a u))) :
    multiplier K a u j • w ∈ Submodule.span K (Set.range
      (fun p : ι × Fin (Module.finrank K (powers K a (u+1))) =>
        multiplier K a (u+1) p.2 • b p.1)) := by
  conv_rhs => rw [← b.sum_repr w]
  rw [Finset.smul_sum]
  apply Submodule.sum_mem
  intro i _
  rw [smul_smul]
  obtain ⟨k,hk⟩ := h i
  rw [← hk]
  have hm := multiplier_spans a (u+1) (powers_step a u k (multiplier_mem (K := K) a u j))
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm
  rw [← hc,Finset.sum_smul]
  apply Submodule.sum_mem
  intro t _
  rw [smul_assoc]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i,t),rfl⟩)

end Multipliers

variable [NumberField K] [AddCommGroup V] [Module K V] [Module E V] [IsScalarTower K E V]

/-- All entries of all the local row matrices, indexed before taking spans. -/
def entries {S : Finset (FinitePlace K)} (b : Basis ι E V) (rows : Place S → ι → V)
    (p : Place S × ι × ι) := b.repr (rows p.1 p.2.1) p.2.2

theorem expansions_of_bounds (S : Finset (FinitePlace K)) (m : ℕ → ℕ)
    (b : Basis ι E V) (ev : ℕ → Dual K V)
    (hev : ∀ a : V, a ≠ 0 → ∀ᶠ n : ℕ in atTop, ev n a ≠ 0)
    (hmul : ∀ (v : Place S) (a : E) (w : V), a ≠ 0 → w ≠ 0 →
      Tendsto (fun n => observed ev m v (a • w) n - observed ev m v w n) atTop (𝓝 0))
    {C : ℝ} (hbase : ∀ (v : Place S) i, ∀ᶠ n : ℕ in atTop,
      observed ev m v (b i) n ≤ C)
    (hb : ∀ (J : Type) [Fintype J] [Nonempty J] (f : J → ι) (a : J → E), (∀ j, a j ≠ 0) →
      Sublinear m (fun n => outsidePlus S (fun j => ev n (a j • b (f j)))) ∧
      ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
        logHeight (fun j => ev n (a j • b (f j))) / (m n:ℝ) ≤ B)
    [Nonempty ι] (rows : Place S → ι → V)
    (hrow : ∀ v, LinearIndependent E (rows v)) :
    let s := fun u => Module.finrank K (powers K (entries b rows) u)
    ∀ u, Expansion S m (fun v i => observed ev m v (rows v i)) (s u)
      (Fintype.card ι * (s (u+1) - s u)) (C+1) := by
  classical
  let A := entries b rows
  intro s u
  let r := Fintype.card ι * (s (u+1) - s u)
  let J := Augmented ι (s u) r
  have hc : Fintype.card (ι × Fin (s u)) + r = Fintype.card J := by
    simp [J,Augmented]
  let e : J ≃ ι × Fin (s (u+1)) := Fintype.equivOfCardEq (by
    rw [← hc,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    unfold r
    rw [← Nat.mul_add,Nat.add_sub_of_le (powers_mono A (Nat.le_succ u))])
  let x : J → V := fun j => multiplier K A (u+1) (e j).2 • b (e j).1
  let X : ℕ → J → K := fun n j => ev n (x j)
  have ind : LinearIndependent K x :=
    (multiplied_independent (multiplier_independent A (u+1)) b.linearIndependent).comp
      e e.injective
  let a : Place S → ι × Fin (s u) → V := fun v p =>
    multiplier K A u p.2 • rows v p.1
  have hspan (v : Place S) (p : ι × Fin (s u)) : a v p ∈ Submodule.span K (Set.range x) := by
    unfold x
    rw [show (fun j : J => multiplier K A (u+1) (e j).2 • b (e j).1) =
      (fun p : ι × Fin (s (u+1)) => multiplier K A (u+1) p.2 • b p.1) ∘ e from rfl,
      e.surjective.range_comp]
    exact multiplied_mem A u b (rows v p.1) (fun i => ⟨(v,p.1,i),rfl⟩) p.2
  have forms (v : Place S) := fixed_forms (a := a v) (x := x)
    (multiplied_independent (multiplier_independent A u) (hrow v)) (hspan v) hc
  choose F hI hmain hmore using forms
  let L := Function.extend absolute F (fun _ _ => 0)
  have he (v : Place S) : L (absolute v) = F v :=
    (absolute_injective S).extend_apply _ _ _
  let : NeZero (s u) := ⟨(powers_pos A u).ne'⟩
  obtain ⟨ho,hh⟩ := hb J (fun j => (e j).1) (fun j => multiplier K A (u+1) (e j).2)
    (fun j => (multiplier_independent (K := K) A (u+1)).ne_zero _)
  refine ⟨L,X,fun v => he v ▸ hI v,nondegenerate_of_independent ind ev hev,ho,hh,?_,?_⟩
  · intro v i j
    have eq (n : ℕ) : rowLog L X m v (.inl (i,j)) n =
        observed ev m v (multiplier K A u j • rows v i) n := by
      rw [rowLog,he]
      exact congrArg (fun y => localLog v y / (m n:ℝ)) (hmain v (i,j) (ev n))
    simp only [eq]
    exact hmul v _ _ ((multiplier_independent (K := K) A u).ne_zero j) ((hrow v).ne_zero i)
  · intro v j
    obtain ⟨k,hk⟩ := hmore v j
    have h₁ := hmul v _ (b (e k).1)
      ((multiplier_independent (K := K) A (u+1)).ne_zero (e k).2) (b.ne_zero _)
    filter_upwards [hbase v (e k).1, h₁.eventually (gt_mem_nhds zero_lt_one)] with n hn hg
    rw [rowLog,he,hk]
    change observed ev m v (x k) n ≤ C + 1
    change observed ev m v (x k) n - observed ev m v (b (e k).1) n < 1 at hg
    linarith


end RPH.Moving.Total
