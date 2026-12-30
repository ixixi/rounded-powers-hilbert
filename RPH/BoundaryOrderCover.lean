module

public import RPH.Meridian
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

@[expose] public section


/-! Crossing from one of two simply connected open sets to the other.
The product convention for the fundamental group is right-to-left. -/
noncomputable section
open Set FundamentalGroup
open scoped unitInterval Classical
namespace RPH.Meridian.Boundary

variable {X : Type} [TopologicalSpace X] {o x y z : X}

theorem via_symm (a : Path o x) (p : Path x y) (b : Path o y) :
    via b p.symm a = (via a p b)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← via_trans, via_homotopic _ (Path.Homotopic.trans_symm p), via_refl]

theorem via_refl_split (a b c : Path o x) :
    via a (.refl x) c = via b (.refl x) c * via a (.refl x) b := by
  rw [← via_trans, Path.refl_trans_refl]

theorem via_switch (a a' : Path o x) (b b' : Path o y) (p : Path x y) :
    via a p b = via b' (.refl y) b * via a' p b' * via a (.refl x) a' := by
  rw [← via_trans, ← via_trans, via_homotopic _ (Path.Homotopic.refl_trans _),
    via_homotopic _ (Path.Homotopic.trans_refl _)]

structure Cover (X : Type) [TopologicalSpace X] where
  U : Bool → Set X
  op : ∀ i, IsOpen (U i)
  sc : ∀ i, IsSimplyConnected (U i)
  all : ∀ y, ∃ i, y ∈ U i

namespace Cover
variable (C : Cover X)

def Both (y : X) := ∀ i, y ∈ C.U i

variable {C} (hx : C.Both x)

include hx in
theorem route_exists (i : Bool) {y : X} (hy : y ∈ C.U i) :
    JoinedIn (C.U i) x y :=
  (C.sc i).isPathConnected.joinedIn _ (hx i) _ hy

def leg (i : Bool) {y : X} (hy : y ∈ C.U i) : Path x y :=
  (route_exists hx i hy).somePath

theorem leg_in (i : Bool) {y : X} (hy : y ∈ C.U i) :
    range (leg hx i hy) ⊆ C.U i :=
  range_subset_iff.mpr (route_exists hx i hy).somePath_mem

variable (a : Path o x)

def arm (i : Bool) {y : X} (hy : y ∈ C.U i) : Path o y :=
  a.trans (leg hx i hy)

theorem trivial (i : Bool) (hy : y ∈ C.U i) (hz : z ∈ C.U i)
    (p : Path y z) (h : range p ⊆ C.U i) :
    via (arm hx a i hy) p (arm hx a i hz) = 1 := by
  unfold arm
  rw [← via_arms]
  obtain ⟨F,_⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp
    (C.sc i)).2 x (((leg hx i hy).trans p).trans (leg hx i hz).symm) (by
      rw [← range_subset_iff, Path.trans_range, Path.trans_range, Path.symm_range]
      exact union_subset (union_subset (leg_in hx i hy) h) (leg_in hx i hz))
  rw [via_homotopic _ ⟨F⟩, via_refl]

theorem root (i : Bool) : via (arm hx a i (hx i)) (.refl x) a = 1 := by
  obtain ⟨F,_⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp
    (C.sc i)).2 x (leg hx i (hx i)) (range_subset_iff.mp (leg_in hx i _))
  unfold via arm
  rw [← via_refl a]
  unfold via
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.mpr
    (show (leg hx i (hx i)).Homotopic _ from ⟨F⟩), Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.trans_refl]

def cross {y : X} (hy : C.Both y) : FundamentalGroup X o :=
  via (arm hx a false (hy false)) (.refl y) (arm hx a true (hy true))

theorem cross_root : cross hx a hx = 1 := by
  unfold cross
  rw [via_refl_split _ a, root, mul_one]
  exact (via_symm _ (.refl _) _).trans (by rw [root, inv_one])

theorem across (hy : C.Both y) (hz : C.Both z)
    (p : Path y z) (h : range p ⊆ C.U false) :
    via (arm hx a true (hy true)) p (arm hx a true (hz true)) =
        cross hx a hz * (cross hx a hy)⁻¹ := by
  rw [via_switch _ (arm hx a false (hy false)) _ (arm hx a false (hz false)),
    trivial hx a false _ _ p h, mul_one]
  unfold cross
  rw [← via_symm]
  rfl

theorem cross_eq (hy : C.Both y) (hz : C.Both z)
    (p : Path y z) (h : ∀ i, range p ⊆ C.U i) :
    cross hx a hz = cross hx a hy := by
  apply mul_inv_eq_one.mp
  rw [← across hx a hy hz p (h false), trivial hx a true _ _ p (h true)]

/-- Going from right to left in the upper set, and back in the lower set. -/
theorem loop (hy : C.Both y) (hz : C.Both z)
    (p : Path y z) (q : Path z y) (h : range p ⊆ C.U true)
    (k : range q ⊆ C.U false) :
    via (arm hx a true (hy true)) (p.trans q) (arm hx a true (hy true)) =
        cross hx a hy * (cross hx a hz)⁻¹ := by
  rw [via_trans _ _ (arm hx a true (hz true)), trivial hx a true _ _ p h, mul_one]
  exact across hx a hz hy q k

theorem generates (K : Subgroup (FundamentalGroup X o))
    (hk : ∀ {y}, ∀ hy : C.Both y, cross hx a hy ∈ K) : K = ⊤ := by
  have jump {y : X} (i j : Bool) (hi : y ∈ C.U i) (hj : y ∈ C.U j) :
      via (arm hx a i hi) (.refl y) (arm hx a j hj) ∈ K := by
    cases i <;> cases j
    · rw [via_refl]; exact K.one_mem
    · exact hk (by rintro (_|_); exact hi; exact hj)
    · have h := hk (y := y) (by rintro (_|_); exact hj; exact hi)
      rw [← inv_inv (via _ _ _), ← via_symm]
      exact K.inv_mem h
    · rw [via_refl]; exact K.one_mem
  let P (y z : X) (p : Path y z) := ∀ (i j : Bool) (hi : y ∈ C.U i) (hj : z ∈ C.U j),
    via (arm hx a i hi) p (arm hx a j hj) ∈ K
  have step {y z : X} (p : Path y z) (i : Bool) (hp : range p ⊆ C.U i) : P y z p := by
    intro j k hj hk'
    have hy := hp p.source_mem_range
    have hz := hp p.target_mem_range
    rw [via_switch _ (arm hx a i hy) _ (arm hx a i hz), trivial hx a i _ _ p hp, mul_one]
    exact K.mul_mem (jump _ _ _ _) (jump _ _ _ _)
  have join {y z w : X} (p : Path y z) (q : Path z w) (r : Path y w)
      (hp : P y z p) (hq : P z w q) (he : (p.trans q).Homotopic r) : P y w r := by
    intro j k hj hk'
    obtain ⟨i,hi⟩ := C.all z
    rw [← via_homotopic _ he, via_trans _ _ (arm hx a i hi)]
    exact K.mul_mem (hq i k hi hk') (hp j i hj hi)
  have h : AllLoops K a univ := by
    intro p _
    have hb := pieces C.U C.op P step join p (fun _ => C.all _)
    rw [via_switch _ (arm hx a true (hx true)) _ (arm hx a true (hx true)), root,
      one_mul, ← inv_inv (via a _ _), ← via_symm]
    change via _ _ _ * (via (arm hx a true (hx true)) (.refl x) a)⁻¹ ∈ K
    rw [root, inv_one, mul_one]
    exact hb true true (hx true) (hx true)
  have hh : AllLoops K (.refl o) univ := by
    apply AllLoops.change a (subset_univ _)
    intro p hp
    simpa only [via, Path.Homotopic.Quotient.mk_trans, Path.trans_symm,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans,
      show (Path.refl o).symm = Path.refl o from rfl, Path.Homotopic.Quotient.trans_refl] using h p hp
  apply top_unique
  intro g _
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  have e : fromPath (.mk p) = g := congrArg fromPath hp
  rw [← e, ← via_id]
  exact hh p (subset_univ _)

end Cover
end RPH.Meridian.Boundary
