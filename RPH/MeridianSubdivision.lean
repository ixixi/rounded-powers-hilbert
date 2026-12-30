module

public import Mathlib.Topology.Subpath
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

@[expose] public section


/-! Subdivision of paths for the generation part of the two-open-set argument. -/
noncomputable section
open Set Path.Homotopic FundamentalGroup
open scoped unitInterval
namespace RPH.Meridian

variable {X : Type*} [TopologicalSpace X] {o x y z : X}

/-- Traverse the middle path between two chosen paths from a common origin. -/
def via (a : Path o x) (p : Path x y) (b : Path o y) : FundamentalGroup X o :=
  fromPath (.mk ((a.trans p).trans b.symm))

theorem via_trans (a : Path o x) (p : Path x y) (b : Path o y)
    (q : Path y z) (c : Path o z) :
    via a (p.trans q) c = via b q c * via a p b := by
  change fromPath _ = fromPath ((Path.Homotopic.Quotient.mk ((a.trans p).trans b.symm)).trans
    (.mk ((b.trans q).trans c.symm)))
  apply congrArg fromPath
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (.symm _) (.mk b), Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

theorem via_arms (a : Path o x) (l : Path x y) (p : Path y z) (r : Path x z) :
    via a ((l.trans p).trans r.symm) a = via (a.trans l) p (a.trans r) := by
  unfold via
  apply congrArg fromPath
  simp [Path.trans_symm]

theorem via_cancel (a : Path o x) (l : Path x y) (p : Path x x) :
    via (a.trans l) ((l.symm.trans p).trans l) (a.trans l) = via a p a := by
  unfold via
  apply congrArg fromPath
  simp only [Path.trans_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
  simp only [← Path.Homotopic.Quotient.trans_assoc (.mk l) (.symm _), Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

theorem via_refl (a : Path o x) : via a (.refl x) a = 1 := by
  change fromPath _ = fromPath (.refl _)
  apply congrArg fromPath
  simp

theorem via_id (p : Path o o) : via (.refl o) p (.refl o) = fromPath (.mk p) := by
  unfold via
  apply congrArg fromPath
  simp [show (Path.refl o).symm = Path.refl o from rfl]

theorem via_homotopic (a : Path o x) {p q : Path x y} (h : p.Homotopic q) (b : Path o y) :
    via a p b = via a q b := by
  unfold via
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.mpr h]

/-- A property of paths which descends to homotopy classes and is stable under
concatenation can be checked on any open cover of the path. -/
theorem pieces {ι : Type*} (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (P : ∀ x y : X, Path x y → Prop)
    (step : ∀ {x y} (p : Path x y), ∀ i, range p ⊆ U i → P x y p)
    (join : ∀ {x y z} (p : Path x y) (q : Path y z) (r : Path x z),
      P x y p → P y z q → (p.trans q).Homotopic r → P x z r)
    (p : Path x y) (hp : ∀ t, ∃ i, p t ∈ U i) : P x y p := by
  obtain ⟨t, ht, hmono, ⟨m, hm⟩, hc⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i => p ⁻¹' U i) (fun i => (hU i).preimage p.continuous)
    (fun s _ => mem_iUnion.mpr (hp s))
  have aux (n : ℕ) : P (p 0) (p (t n)) (p.subpath 0 (t n)) := by
    induction n with
    | zero =>
      rw [ht, Path.subpath_self]
      obtain ⟨i, hi⟩ := hp 0
      exact step _ i (by simpa using hi)
    | succ n ih =>
      obtain ⟨i, hi⟩ := hc n
      refine join _ (p.subpath (t n) (t (n+1))) _ ih (step _ i ?_)
        (subpath_trans_subpath _ _ _ _)
      rw [Path.range_subpath_of_le _ _ _ (hmono (Nat.le_succ n))]
      exact image_subset_iff.mpr hi
  have h := aux m
  rw [hm m le_rfl, Path.subpath_zero_one] at h
  have cast {u v : X} (a : u = x) (b : v = y) : P u v (p.cast a b) → P x y p := by
    subst u v
    exact id
  exact cast p.source p.target h

def transport (a : Path o x) : FundamentalGroup X x →* FundamentalGroup X o where
  toFun g := fromPath (((.mk a : Path.Homotopic.Quotient o x).trans g.toPath).trans (.mk a.symm))
  map_one' := via_refl a
  map_mul' g h := by
    obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    obtain ⟨q,hq⟩ := Path.Homotopic.Quotient.mk_surjective h.toPath
    have ep : fromPath (.mk p) = g := congrArg fromPath hp
    have eq : fromPath (.mk q) = h := congrArg fromPath hq
    rw [← ep, ← eq]
    exact via_trans a q a p a

theorem transport_mk (a : Path o x) (p : Path x x) :
    transport a (fromPath (.mk p)) = via a p a := rfl

def AllLoops (K : Subgroup (FundamentalGroup X o)) (a : Path o x) (U : Set X) : Prop :=
  ∀ (p : Path x x), range p ⊆ U → via a p a ∈ K

theorem AllLoops.change {K : Subgroup (FundamentalGroup X o)} {a : Path o x}
    {U : Set X} (q : Path x y) (hq : range q ⊆ U)
    (h : AllLoops K (a.trans q) U) : AllLoops K a U := by
  intro p hp
  rw [← via_cancel a q p]
  apply h
  simp only [Path.trans_range, Path.symm_range]
  exact union_subset (union_subset hq hp) hq

/-- A common base point and paths to all endpoints lying in every relevant
piece let us deduce generation from generation on the pieces. -/
theorem AllLoops.cover {K : Subgroup (FundamentalGroup X o)} {a : Path o x}
    {S : Set X} {ι : Type*} (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hs : ∀ i, U i ⊆ S) (hc : ∀ y ∈ S, ∃ i, y ∈ U i)
    (hb : ∀ y ∈ S, ∃ l : Path x y, ∀ i, y ∈ U i → range l ⊆ U i)
    (h : ∀ i, AllLoops K a (U i)) : AllLoops K a S := by
  let good (y : X) (l : Path x y) := ∀ i, y ∈ U i → range l ⊆ U i
  let P (y z : X) (p : Path y z) := y ∈ S ∧ z ∈ S ∧
    ∀ (l : Path x y) (r : Path x z), good y l → good z r →
      via (a.trans l) p (a.trans r) ∈ K
  have step {y z} (p : Path y z) (i : ι) (hp : range p ⊆ U i) : P y z p := by
    have hy := hp p.source_mem_range
    have hz := hp p.target_mem_range
    refine ⟨hs i hy, hs i hz, fun l r hl hr => ?_⟩
    rw [← via_arms]
    apply h i
    simp only [Path.trans_range, Path.symm_range]
    exact union_subset (union_subset (hl i hy) hp) (hr i hz)
  have join {y z w} (p : Path y z) (q : Path z w) (r : Path y w)
      (hp : P y z p) (hq : P z w q) (he : (p.trans q).Homotopic r) : P y w r := by
    obtain ⟨b, hbb⟩ := hb z hq.1
    refine ⟨hp.1, hq.2.1, fun l s hl hs' => ?_⟩
    rw [← via_homotopic _ he, via_trans _ _ (a.trans b)]
    exact K.mul_mem (hq.2.2 b s hbb hs') (hp.2.2 l b hl hbb)
  intro p hp
  have hP := pieces U hU P step join p (fun t => hc _ (hp (mem_range_self t)))
  have hr : good x (.refl x) := fun i hi => by simpa using hi
  have ha := hP.2.2 (.refl x) (.refl x) hr hr
  rw [← via_arms] at ha
  have he : (((Path.refl x).trans p).trans (Path.refl x).symm).Homotopic p := by
    apply Path.Homotopic.Quotient.eq.mp
    simp [show (Path.refl x).symm = Path.refl x from rfl]
  rwa [via_homotopic _ he] at ha

end RPH.Meridian
