module

public import RPH.GenericWeights
public import RPH.Weight

@[expose] public section


/-! Global and local image bases for a relation of least affine degree.
All changes of coordinates take place after passing to the image. -/
noncomputable section
open Filter Module
open scoped Classical Topology
namespace RPH.GenericBasis
variable {A I ν : Type} {E V : Type} [Field E] [AddCommGroup V] [Module E V]

theorem first_degree (degree : A → ℕ) (x : A → V) (h : ¬LinearIndependent E x) :
    ∃ d, LinearIndepOn E x {i | degree i < d} ∧ ¬LinearIndepOn E x {i | degree i ≤ d} := by
  by_cases hs : ∃ d, ¬LinearIndepOn E x {i | degree i ≤ d}
  · let d := Nat.find hs
    refine ⟨d,?_,Nat.find_spec hs⟩
    cases hd : d with
    | zero => simp
    | succ n =>
      have hn : n < Nat.find hs := by change n < d; omega
      simpa only [Nat.lt_succ_iff] using not_not.mp (Nat.find_min hs hn)
  · exfalso
    push Not at hs
    apply h
    apply linearIndependent_iff_finset_linearIndependent.mpr
    intro s
    obtain ⟨d,hd⟩ := Finite.exists_le (fun i : ↥s => degree i)
    exact (hs d).mono (t := (s : Set A)) (fun i hi => hd ⟨i,hi⟩)

/-- A set indexing a common basis. A is the finite box, x its image. -/
structure Selection (E : Type) [Field E] [Module E V] (degree : A → ℕ) (x : A → V)
    (d : ℕ) where
  kept : Set A
  low : ∀ i, degree i < d → i ∈ kept
  upper : ∀ i, degree i ≤ d
  missing : A
  absent : missing ∉ kept
  basis : Basis (↥kept) E V
  row : ∀ i : ↥kept, basis i = x i

variable {degree : A → ℕ} {x : A → V} {d : ℕ}

theorem select (hu : ∀ i, degree i ≤ d)
    (hs : Submodule.span E (Set.range x) = ⊤)
    (hl : LinearIndepOn E x {i | degree i < d}) (hn : ¬LinearIndependent E x) :
    Nonempty (Selection E degree x d) := by
  obtain ⟨s,_,hs',hspan,hi⟩ := exists_linearIndepOn_extension hl (Set.subset_univ _)
  have he : ∃ t, t ∉ s := by
    by_contra! ht
    have : s = Set.univ := Set.eq_univ_of_forall ht
    rw [this,linearIndepOn_univ_iff] at hi
    exact hn hi
  obtain ⟨t,ht⟩ := he
  have h : ⊤ ≤ Submodule.span E (Set.range (fun i : ↥s => x i)) := by
    rw [← hs,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    have h := hspan ⟨i,Set.mem_univ _,rfl⟩
    rwa [show Set.range (fun i : ↥s => x i) = x '' s by
      ext y; simp [Set.mem_range,Set.mem_image]]
  exact ⟨⟨s,fun _ hi => hs' hi,hu,t,ht,Basis.mk hi h,fun i => Basis.mk_apply _ _ _⟩⟩

theorem missing_degree (P : Selection E degree x d) : degree P.missing = d :=
  le_antisymm (P.upper _) (le_of_not_gt (fun h => P.absent (P.low _ h)))

/-- Triangularity is needed only in the image. -/
def Triangular (E : Type) [Field E] [Module E V] (degree : A → ℕ) (x y : A → V) : Prop :=
  ∀ i, x i - y i ∈ Submodule.span E (x '' {j | degree j < degree i})

theorem local_span (P : Selection E degree x d) {y : A → V}
    (ht : Triangular E degree x y) :
    ⊤ ≤ Submodule.span E (Set.range (fun i : ↥P.kept => y i)) := by
  let U := Submodule.span E (Set.range (fun i : ↥P.kept => y i))
  have hx (i : ↥P.kept) : x i ∈ U := by
    induction i using WellFounded.induction (measure (fun i : ↥P.kept => degree i)).wf with
    | h i ih =>
      have h : Submodule.span E (x '' {j | degree j < degree i}) ≤ U := by
        rw [Submodule.span_le]
        rintro _ ⟨j,hj,rfl⟩
        exact ih ⟨j,P.low _ (lt_of_lt_of_le hj (P.upper _))⟩ hj
      exact (sub_add_cancel (x i) (y i)) ▸
        U.add_mem (h (ht i)) (Submodule.subset_span ⟨i,rfl⟩)
  rw [← P.basis.span_eq,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  rw [P.row]
  exact hx i

variable [Fintype A]

def localBasis (P : Selection E degree x d) {y : A → V}
    (ht : Triangular E degree x y) : Basis (↥P.kept) E V :=
  basisOfTopLeSpanOfCardEqFinrank (fun i : ↥P.kept => y i)
    (local_span P ht) (finrank_eq_card_basis P.basis).symm

theorem localBasis_apply (P : Selection E degree x d) {y : A → V}
    (ht : Triangular E degree x y) (i : ↥P.kept) :
    localBasis P ht i = y i := by
  simp [localBasis]

/-- The i-th correction is written in the *global* basis. -/
def correction (P : Selection E degree x d) (y : A → V) (i : A) (j : ↥P.kept) : E :=
  P.basis.repr (x i - y i) j

omit [Fintype A] in
theorem correction_zero (P : Selection E degree x d) {y : A → V}
    (ht : Triangular E degree x y) (i : A) (j : ↥P.kept) (h : degree i ≤ degree j) :
    correction P y i j = 0 := by
  have hh : Submodule.span E (x '' {k | degree k < degree i}) ≤
      LinearMap.ker (P.basis.coord j) := by
    rw [Submodule.span_le]
    rintro _ ⟨k,hk,rfl⟩
    let k' : ↥P.kept := ⟨k,P.low k (lt_of_lt_of_le hk (P.upper _))⟩
    have hne : k' ≠ j := fun h' =>
      (lt_of_lt_of_le (show degree k' < degree i from hk) h).ne
        (congrArg (fun z : ↥P.kept => degree z) h')
    rw [SetLike.mem_coe,LinearMap.mem_ker,← show P.basis k' = x k from P.row k']
    simp [Basis.coord_apply,Ne.symm hne]
  exact LinearMap.mem_ker.mp (hh (ht i))



theorem expansion (P : Selection E degree x d) {y : A → V}
    (ht : Triangular E degree x y) (i : A) (k : ↥P.kept) :
    (localBasis P ht).repr (y i) k = P.basis.repr (x i) k - correction P y i k +
      ∑ j : ↥P.kept, (localBasis P ht).repr (y i) j * correction P y j k := by
  let B := localBasis P ht
  have h : ∑ j : ↥P.kept, B.repr (y i) j • (x j - y j) =
      (∑ j : ↥P.kept, B.repr (y i) j • P.basis j) - y i := by
    simp only [smul_sub,Finset.sum_sub_distrib,P.row]
    have e : ∑ j : ↥P.kept, B.repr (y i) j • y j = y i := by
      simpa only [B,localBasis_apply] using B.sum_repr (y i)
    rw [e]
  have he := congrArg (P.basis.coord k) h
  simp only [map_sum,map_smul,map_sub,smul_eq_mul,Basis.coord_apply] at he
  have hsum : ∑ j : ↥P.kept, B.repr (y i) j * P.basis.repr (P.basis j) k =
      B.repr (y i) k := by
    simp [Basis.repr_self,Finsupp.single_apply]
  rw [hsum] at he
  simp only [correction,map_sub,Finsupp.sub_apply]
  change _ = _ - (_ - _) + ∑ j, B.repr (y i) j * (_ - _)
  rw [he]
  ring

theorem top_coeff (P : Selection E degree x d) {y : A → V}
    (ht : Triangular E degree x y) (i : A) (k : ↥P.kept) (hk : degree k = d) :
    (localBasis P ht).repr (y i) k = P.basis.repr (x i) k := by
  have h (j) : correction P y j k = 0 :=
    correction_zero P ht _ _ ((P.upper j).trans_eq hk.symm)
  rw [expansion P ht]; simp [h]

theorem next_coeff (P : Selection E degree x d) {y : A → V}
    (ht : Triangular E degree x y) (i : A) (k : ↥P.kept) (hk : degree k + 1 = d) :
    (localBasis P ht).repr (y i) k = P.basis.repr (x i) k - correction P y i k +
      ∑ j : ↥P.kept, P.basis.repr (x i) j * correction P y j k := by
  rw [expansion P ht]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : degree j = d
  · rw [top_coeff P ht i j hj]
  · have h := P.upper j
    rw [correction_zero P ht j k (by omega),mul_zero,mul_zero]

variable [Fintype ν]

/-- Local bounds for every nonzero coefficient use a basis at each place,
not a separate choice of row indices for each place. -/
theorem pivot_bound (P : Selection E degree x d) {y : ν → A → V}
    (ht : ∀ v, Triangular E degree x (y v))
    (L : ν → V → ℕ → ℝ) (w : ν → A → ℝ)
    (hl : MovingLower E L ↥P.kept)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ v i, L v (y v i) n ≤ w v i + ε)
    (hp : ∀ i, ∑ v, w v i = 0)
    (i : A) (k : ↥P.kept) (v : ν)
    (hn : (localBasis P (ht v)).repr (y v i) k ≠ 0) : w v k ≤ w v i := by
  apply exchange_weight (fun v => localBasis P (ht v)) (fun v => y v i)
    L (fun v j => w v j) (fun v => w v i) hl _ (fun j => hp j) v k hn
  intro ε hε
  filter_upwards [hu ε hε] with n h v j
  rw [localBasis_apply]
  exact ⟨h v j,h v i⟩

theorem next_zero (P : Selection E degree x d) {y : ν → A → V}
    (ht : ∀ v, Triangular E degree x (y v))
    (L : ν → V → ℕ → ℝ) (w : ν → A → ℝ)
    (hl : MovingLower E L ↥P.kept)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ v i, L v (y v i) n ≤ w v i + ε)
    (hp : ∀ i, ∑ v, w v i = 0)
    (k : ↥P.kept) (hk : degree k + 1 = d) (v : ν)
    (hg : w v P.missing < w v k) :
    P.basis.repr (x P.missing) k - correction P (y v) P.missing k +
      ∑ j : ↥P.kept, P.basis.repr (x P.missing) j * correction P (y v) j k = 0 := by
  rw [← next_coeff P (ht v) _ _ hk]
  by_contra hn
  exact (not_le_of_gt hg) (pivot_bound P ht L w hl hu hp _ k v hn)


theorem top_weight_eq (P : Selection E degree x d) {y : ν → A → V}
    (ht : ∀ v, Triangular E degree x (y v))
    (L : ν → V → ℕ → ℝ) (w : ν → A → ℝ)
    (hl : MovingLower E L ↥P.kept)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ v i, L v (y v i) n ≤ w v i + ε)
    (hp : ∀ i, ∑ v, w v i = 0)
    (k : ↥P.kept) (hk : degree k = d) (hn : P.basis.repr (x P.missing) k ≠ 0) :
    ∀ v, w v k = w v P.missing := by
  have h (v) : w v k ≤ w v P.missing :=
    pivot_bound P ht L w hl hu hp _ k v (by rw [top_coeff P _ _ k hk];exact hn)
  exact congrFun (balanced_eq h (hp _) (hp _))

omit [Fintype A] in
theorem finite_relation (degree : A → ℕ) (x : A → V) (h : ¬LinearIndependent E x) :
    ∃ (d : ℕ) (s : Finset A), (∀ i ∈ s, degree i ≤ d) ∧
      LinearIndepOn E x {i | degree i < d} ∧ ¬LinearIndepOn E x (s : Set A) := by
  obtain ⟨d,hlo,hno⟩ := first_degree degree x h
  rw [linearIndepOn_iff_linearIndepOn_finset] at hno
  push Not at hno
  obtain ⟨s,hs,hn⟩ := hno
  exact ⟨d,s,fun _ hi => hs hi,hlo,hn⟩

def imageRow (E : Type) [Field E] [Module E V] (x : A → V) :
    A → Submodule.span E (Set.range x) :=
  fun i => ⟨x i,Submodule.subset_span ⟨i,rfl⟩⟩

omit [Fintype A] in
theorem image_selection (hu : ∀ i, degree i ≤ d)
    (hl : LinearIndepOn E x {i | degree i < d}) (hn : ¬LinearIndependent E x) :
    Nonempty (Selection E degree (imageRow E x) d) := by
  let U := Submodule.span E (Set.range x)
  have hm : U.subtype ∘ imageRow E x = x := rfl
  apply select hu
  · apply top_unique
    intro y _
    have h : y.val ∈ Submodule.map U.subtype (Submodule.span E (Set.range (imageRow E x))) := by
      rw [Submodule.map_span,← Set.range_comp,hm]
      exact y.property
    obtain ⟨w,hw,he⟩ := h
    exact (show w = y from Subtype.ext he) ▸ hw
  · have hl' : LinearIndepOn E (U.subtype ∘ imageRow E x) {i | degree i < d} := hl
    exact LinearIndependent.of_comp U.subtype hl'
  · intro hi
    apply hn
    rw [← hm]
    exact hi.map' U.subtype (LinearMap.ker_eq_bot.mpr U.subtype_injective)

end RPH.GenericBasis
