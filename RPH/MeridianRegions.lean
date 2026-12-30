/-
The two-segment argument below adapts Mathlib.Analysis.Normed.Module.Connected
(Copyright (c) 2023 Sébastien Gouëzel, Apache 2.0).
-/
module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import RPH.MeridianSubdivision

@[expose] public section


/-! Splitting a convex region across an unpunctured strip. -/
noncomputable section
open Set
open scoped Convex Classical
namespace RPH.Meridian

abbrev Base (V : Finset ℂ) := ↥((↑V : Set ℂ)ᶜ)
def region (V : Finset ℂ) (S : Set ℂ) : Set (Base V) := Subtype.val ⁻¹' S
def marks (V : Finset ℂ) (S : Set ℂ) := V.filter (· ∈ S)

variable {V : Finset ℂ} {S : Set ℂ}

theorem mem_marks {z : ℂ} : z ∈ marks V S ↔ z ∈ V ∧ z ∈ S :=
  Finset.mem_filter

theorem open_region (h : IsOpen S) : IsOpen (region V S) :=
  h.preimage continuous_subtype_val

theorem join_region (ho : IsOpen S) (hc : Convex ℝ S) {a b : Base V}
    (ha : a ∈ region V S) (hb : b ∈ region V S) :
    ∃ p : Path a b, range p ⊆ region V S := by
  suffices h : JoinedIn (region V S) a b from
    ⟨h.somePath, range_subset_iff.mpr h.somePath_mem⟩
  apply (Topology.IsInducing.subtypeVal.joinedIn_image ha hb).mp
  change a.val ∈ S at ha
  change b.val ∈ S at hb
  rcases eq_or_ne a b with h | h
  · subst b
    exact .refl ⟨a,ha,rfl⟩
  let c := (2 : ℝ)⁻¹ • (a.val + b.val)
  let x := (2 : ℝ)⁻¹ • (b.val - a.val)
  have Ia : c - x = a.val := by dsimp only [c,x]; module
  have Ib : c + x = b.val := by dsimp only [c,x]; module
  have cc : c ∈ S := by
    rw [show c = (2 : ℝ)⁻¹ • a.val + (2 : ℝ)⁻¹ • b.val from smul_add ..]
    exact hc ha hb (by norm_num) (by norm_num) (by norm_num)
  have xne : x ≠ 0 := by
    simpa [x] using sub_ne_zero.mpr (show b.val ≠ a.val from fun e => h (Subtype.ext e.symm))
  obtain ⟨y, hy⟩ := exists_linearIndependent_pair_of_one_lt_rank
    (show 1 < Module.rank ℝ ℂ from by rw [Complex.rank_real_complex]; norm_num) xne
  have bad (d : ℂ) (hd : d ∉ V) (hd' : d = c + x ∨ d = c - x) :
      Set.Countable {t : ℝ | ([d -[ℝ] c + t • y] ∩ (V : Set ℂ)).Nonempty} := by
    apply countable_ofPred_nonempty_of_disjoint _ (fun t => inter_subset_right)
      V.finite_toSet.countable
    intro t t' htt'
    apply disjoint_iff_inter_eq_empty.mpr
    have N : {d} ∩ (V : Set ℂ) = ∅ := singleton_inter_eq_empty.mpr hd
    rw [inter_assoc, inter_comm (↑V : Set ℂ), inter_assoc, inter_self, ← inter_assoc,
      ← subset_empty_iff, ← N]
    apply inter_subset_inter_left
    apply Eq.subset
    rcases hd' with rfl | rfl
    · exact segment_inter_eq_endpoint_of_linearIndependent_of_ne hy htt'.symm c
    · rw [sub_eq_add_neg]
      apply segment_inter_eq_endpoint_of_linearIndependent_of_ne _ htt'.symm
      convert hy.units_smul ![-1, 1]
      simp [← List.ofFn_inj]
  have A := bad _ a.property (.inr Ia.symm)
  have B := bad _ b.property (.inl Ib.symm)
  have op : IsOpen {t : ℝ | c + t • y ∈ S} :=
    ho.preimage (show Continuous (fun t : ℝ => c + t • y) from by fun_prop)
  obtain ⟨t, ht, hnot⟩ := ((A.union B).dense_compl ℝ).inter_open_nonempty _ op
    ⟨0, by simpa using cc⟩
  simp only [compl_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq,
    not_nonempty_iff_eq_empty] at hnot
  have step (d : ℂ) (hd : d ∈ S) (h : [d -[ℝ] c + t • y] ∩ (↑V : Set ℂ) = ∅) :
      JoinedIn (Subtype.val '' region V S) d (c + t • y) := by
    apply JoinedIn.of_segment_subset
    intro z hz
    have hv : z ∉ V := fun he => (disjoint_iff_inter_eq_empty.mpr h).le_bot ⟨hz,he⟩
    exact ⟨⟨z,hv⟩,hc.segment_subset hd ht hz,rfl⟩
  exact (step _ ha hnot.1).trans (step _ hb hnot.2).symm

/-- A horizontal or vertical line separates any two distinct points. -/
theorem separate {a b : ℂ} (hab : a ≠ b) : ∃ f : ℂ →L[ℝ] ℝ, f a < f b := by
  have go (f : ℂ →L[ℝ] ℝ) (h : f a ≠ f b) : ∃ g : ℂ →L[ℝ] ℝ, g a < g b := by
    rcases lt_or_gt_of_ne h with h | h
    · exact ⟨f,h⟩
    · exact ⟨-f,neg_lt_neg h⟩
  by_cases hr : a.re = b.re
  · exact go Complex.imCLM (fun e => hab (Complex.ext hr e))
  · exact go Complex.reCLM hr

structure Cut (V : Finset ℂ) (S : Set ℂ) where
  left : Set ℂ
  right : Set ℂ
  open_left : IsOpen left
  open_right : IsOpen right
  convex_left : Convex ℝ left
  convex_right : Convex ℝ right
  union_eq : left ∪ right = S
  point : Base V
  common : point.val ∈ left ∩ right
  clear : ∀ v ∈ V, v ∈ left → v ∉ right
  smaller_left : (marks V left).card < (marks V S).card
  smaller_right : (marks V right).card < (marks V S).card

theorem exists_cut (ho : IsOpen S) (hc : Convex ℝ S)
    {a b : ℂ} (ha : a ∈ marks V S) (hb : b ∈ marks V S) (hab : a ≠ b) :
    Nonempty (Cut V S) := by
  obtain ⟨f,hf⟩ := separate hab
  let T := (marks V S).filter (fun v => f a < f v)
  obtain ⟨d,hd,hmin⟩ := Finset.exists_min_image T f ⟨b,Finset.mem_filter.mpr ⟨hb,hf⟩⟩
  obtain ⟨hd',had⟩ := Finset.mem_filter.mp hd
  obtain ⟨u,hu,hud⟩ := exists_between had
  obtain ⟨v,huv,hv⟩ := exists_between hud
  obtain ⟨t,hut,htv⟩ := exists_between huv
  have M := (mem_marks.mp ha).2
  obtain ⟨p,hp,ep⟩ := hc.isPreconnected.intermediate_value M (mem_marks.mp hd').2
    f.continuous.continuousOn (show t ∈ Icc (f a) (f d) from
      ⟨(hu.trans hut).le,(htv.trans hv).le⟩)
  let L := S ∩ {z | f z < v}
  let R := S ∩ {z | u < f z}
  have clear (z : ℂ) (hz : z ∈ V) (hl : z ∈ L) (hr : z ∈ R) : False := by
    have hle := hmin z (Finset.mem_filter.mpr ⟨mem_marks.mpr ⟨hz,hl.1⟩,hu.trans hr.2⟩)
    exact (not_le_of_gt (lt_trans hl.2 hv)) hle
  have pl : p ∈ L := ⟨hp,by change f p < v; rw [ep]; exact htv⟩
  have pr : p ∈ R := ⟨hp,by change u < f p; rw [ep]; exact hut⟩
  have smaller {U : Set ℂ} (hs : U ⊆ S) (z : ℂ) (hz : z ∈ marks V S) (hn : z ∉ U) :
      (marks V U).card < (marks V S).card := by
    apply Finset.card_lt_card
    constructor
    · intro w hw
      exact mem_marks.mpr ⟨(mem_marks.mp hw).1,hs (mem_marks.mp hw).2⟩
    · exact fun h => hn (mem_marks.mp (h hz)).2
  refine ⟨⟨L,R,ho.inter (isOpen_lt f.continuous continuous_const),
    ho.inter (isOpen_lt continuous_const f.continuous),
    hc.inter (convex_halfSpace_lt f.toLinearMap.isLinear _),
    hc.inter (convex_halfSpace_gt f.toLinearMap.isLinear _),?_,
    ⟨p,fun h => clear p h pl pr⟩,⟨pl,pr⟩,clear,
    smaller inter_subset_left d hd' (fun h => (not_lt_of_ge hv.le) h.2),
    smaller inter_subset_left a ha (fun h => (not_lt_of_ge hu.le) h.2)⟩⟩
  apply Subset.antisymm (union_subset inter_subset_left inter_subset_left)
  intro w hw
  rcases lt_or_ge (f w) v with h | h
  · exact Or.inl ⟨hw,h⟩
  · exact Or.inr ⟨hw,huv.trans_le h⟩


theorem Cut.glue (C : Cut V S) {o : Base V} {K : Subgroup (FundamentalGroup (Base V) o)}
    (a : Path o C.point)
    (hL : AllLoops K a (region V C.left))
    (hR : AllLoops K a (region V C.right)) :
    AllLoops K a (region V S) := by
  let U (b : Bool) := region V (if b then C.left else C.right)
  have cov (y : Base V) (hy : y ∈ region V S) : y.val ∈ C.left ∨ y.val ∈ C.right :=
    (C.union_eq.symm ▸ (show y.val ∈ S from hy) : y.val ∈ C.left ∪ C.right)
  apply AllLoops.cover U
  · rintro (_|_)
    · exact open_region C.open_right
    · exact open_region C.open_left
  · rintro (_|_) y hy <;> change y.val ∈ S <;> rw [← C.union_eq]
    · exact Or.inr hy
    · exact Or.inl hy
  · intro y hy
    rcases cov y hy with h | h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  · intro y hy
    by_cases hl : y.val ∈ C.left
    · by_cases hr : y.val ∈ C.right
      · obtain ⟨p,hp⟩ := join_region (C.open_left.inter C.open_right)
          (C.convex_left.inter C.convex_right) (a := C.point) (b := y) C.common ⟨hl,hr⟩
        refine ⟨p,?_⟩
        rintro (_|_) _ z hz
        · exact (hp hz).2
        · exact (hp hz).1
      · obtain ⟨p,hp⟩ := join_region C.open_left C.convex_left (a := C.point)
          (b := y) C.common.1 hl
        refine ⟨p,?_⟩
        rintro (_|_) h
        · exact (hr h).elim
        · exact hp
    · obtain ⟨p,hp⟩ := join_region C.open_right C.convex_right (a := C.point)
        (b := y) C.common.2 ((cov y hy).resolve_left hl)
      refine ⟨p,?_⟩
      rintro (_|_) h
      · exact hp
      · exact (hl h).elim
  · rintro (_|_)
    · exact hR
    · exact hL

end RPH.Meridian
