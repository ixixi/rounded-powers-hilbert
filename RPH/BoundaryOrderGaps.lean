module

public import RPH.BoundaryOrderChart

@[expose] public section


/-! The crossing class depends only on the gap between consecutive rays.
The ordered product of the successive differences telescopes. -/
noncomputable section
open Set FundamentalGroup
open scoped Classical
namespace RPH.Meridian.Boundary
variable {V : Finset ℂ} {o x y z : Base V}

namespace Axis
variable (A : Axis V)

def left (t : ℂ) : Finset ↥V := Finset.univ.filter (fun v => A.X v.val < A.X t)
def through (v : ↥V) : Finset ↥V := insert v (A.left v.val)

@[simp] theorem mem_left {v : ↥V} {t : ℂ} :
    v ∈ A.left t ↔ A.X v.val < A.X t := by simp [left]

theorem gap (z : Base V) : A.cover.Both z ↔ ∀ v : ↥V, A.X z.val ≠ A.X v.val := by
  constructor
  · intro h v e
    have u : Y true v.val < Y true z.val := h true v e
    have l : Y false v.val < Y false z.val := h false v e
    simp only [Y_true,Y_false,neg_lt_neg_iff] at u l
    exact lt_asymm u l
  · exact fun h _ v e => (h v e).elim

def band (S : Finset ↥V) : Set ℂ :=
  ⋂ v : ↥V, if v ∈ S then {z | A.X v.val < A.X z} else {z | A.X z < A.X v.val}

theorem band_open (S : Finset ↥V) : IsOpen (A.band S) := by
  apply isOpen_iInter_of_finite
  intro v
  split
  · exact isOpen_lt continuous_const A.X.continuous
  · exact isOpen_lt A.X.continuous continuous_const

theorem band_convex (S : Finset ↥V) : Convex ℝ (A.band S) := by
  apply convex_iInter
  intro v
  split
  · exact convex_halfSpace_gt A.X.toLinearMap.isLinear _
  · exact convex_halfSpace_lt A.X.toLinearMap.isLinear _

theorem band_mem (hy : A.cover.Both y) : y.val ∈ A.band (A.left y.val) := by
  refine mem_iInter.mpr fun v => ?_
  split
  next h => exact A.mem_left.mp h
  next h => exact lt_of_le_of_ne (not_lt.mp (mt A.mem_left.mpr h)) ((A.gap y).mp hy v)

theorem band_both {S : Finset ↥V} (h : z.val ∈ A.band S) : A.cover.Both z := by
  rw [A.gap]
  intro v
  have h' := mem_iInter.mp h v
  split at h'
  · exact ne_of_gt h'
  · exact ne_of_lt h'

variable {A} (hx : A.cover.Both x) (a : Path o x)
include hx

theorem same_gap (hy : A.cover.Both y) (hz : A.cover.Both z)
    (e : A.left y.val = A.left z.val) :
    Cover.cross hx a hz = Cover.cross hx a hy := by
  have h : z.val ∈ A.band (A.left y.val) := e.symm ▸ A.band_mem hz
  obtain ⟨p,hp⟩ := join_region (A.band_open _) (A.band_convex _) (a := y) (b := z)
    (A.band_mem hy) h
  exact Cover.cross_eq hx a hy hz p fun i w hw => A.band_both (z := w) (hp hw) i

theorem gap_values :
    ∃ F : Finset ↥V → FundamentalGroup (Base V) o,
      ∀ (y : Base V) (hy : A.cover.Both y), F (A.left y.val) = Cover.cross hx a hy := by
  have aux (S : Finset ↥V) : ∃ g : FundamentalGroup (Base V) o,
      ∀ (y : Base V) (hy : A.cover.Both y), A.left y.val = S → g = Cover.cross hx a hy := by
    by_cases h : ∃ z : Base V, A.cover.Both z ∧ A.left z.val = S
    · obtain ⟨z,hz,ez⟩ := h
      exact ⟨Cover.cross hx a hz, fun y hy ey => same_gap hx a hy hz (ey.trans ez.symm)⟩
    · exact ⟨1,fun y hy ey => False.elim (h ⟨y,hy,ey⟩)⟩
  choose F hF using aux
  exact ⟨F,fun y hy => hF _ y hy rfl⟩

omit hx
variable (A) {G : Type*} [Group G] (F : Finset ↥V → G) (f : ↥V → G)

def Initial (S : Finset ↥V) : Prop := ∀ v ∈ S, A.left v.val ⊆ S

theorem initial_left (t : ℂ) : A.Initial (A.left t) := by
  intro v hv w hw
  exact A.mem_left.mpr ((A.mem_left.mp hw).trans (A.mem_left.mp hv))

theorem telescopes (hf : ∀ v, f v = F (A.through v) * (F (A.left v.val))⁻¹)
    (S : Finset ↥V) (hs : A.Initial S) :
    ∃ L : List ↥V, L.Nodup ∧ L.Pairwise (fun v w => A.X w.val < A.X v.val) ∧
      (∀ v, v ∈ L ↔ v ∈ S) ∧
      (L.map f).prod = F S * (F ∅)⁻¹ := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | h
    · exact ⟨[], by simp⟩
    obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image S (fun w => A.X w.val) h
    have he : S = A.through v := by
      ext w
      simp only [through,Finset.mem_insert,mem_left]
      constructor
      · intro hw
        rcases (hmax w hw).eq_or_lt with e|e
        · exact .inl (A.injective e)
        · exact .inr e
      · rintro (rfl|hw)
        · exact hv
        · exact hs v hv (A.mem_left.mpr hw)
    have hn : v ∉ A.left v.val := by simp
    have lt : A.left v.val ⊂ S := ⟨hs v hv,fun h => hn (h hv)⟩
    obtain ⟨L,nd,ord,mem,e⟩ := ih _ lt (A.initial_left _)
    refine ⟨v :: L, List.nodup_cons.mpr ⟨fun h => hn ((mem v).mp h),nd⟩,?_,?_,?_⟩
    · exact List.pairwise_cons.mpr ⟨fun w hw => A.mem_left.mp ((mem w).mp hw),ord⟩
    · intro w
      rw [List.mem_cons,mem,he,through,Finset.mem_insert]
    · rw [List.map_cons,List.prod_cons,e,hf,he]
      simp [mul_assoc]

theorem gaps_mem (hf : ∀ v, f v = F (A.through v) * (F (A.left v.val))⁻¹)
    (hu : F Finset.univ = 1) (t : ℂ) :
    F (A.left t) ∈ Subgroup.closure (Set.range f) := by
  let K := Subgroup.closure (Set.range f)
  have aux (S) (hs : A.Initial S) : F S * (F ∅)⁻¹ ∈ K := by
    obtain ⟨L,-,-,-,e⟩ := A.telescopes F f hf S hs
    rw [← e]
    apply K.list_prod_mem
    intro g hg
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hg
    exact Subgroup.subset_closure (mem_range_self v)
  have h := aux Finset.univ (fun _ _ => Finset.subset_univ _)
  rw [hu,one_mul] at h
  simpa [K] using K.mul_mem (aux (A.left t) (A.initial_left t)) (K.inv_mem h)

end Axis
end RPH.Meridian.Boundary
