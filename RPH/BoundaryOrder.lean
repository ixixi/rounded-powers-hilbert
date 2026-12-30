module

public import RPH.BoundaryOrderOuter

@[expose] public section


/-! A single system of generating positive meridians with prescribed radius
bounds and a compatible boundary order. In the coordinate at infinity,
the positive turn is the inverse of their product. -/
noncomputable section
open Set FundamentalGroup
open scoped Classical
namespace RPH.Meridian
open Boundary

variable {V : Finset ℂ}

/-- The list is in multiplication order. In the fundamental group, the last
factor is traversed first, so the punctures are visited in increasing order
of their oblique projections. -/
theorem exists_ordered_generators (o : Base V) (δ : ↥V → ℝ) (hδ : ∀ v, 0 < δ v)
    (D : ℝ) :
    ∃ (b : ∀ v : ↥V, Based o v) (B : Outer V) (a : Path o B.start)
      (A : Axis V) (L : List ↥V),
      D < B.r ∧ (∀ v, (b v).radius.r < δ v) ∧
      (∀ v, Metric.closedBall v.val (b v).radius.r ⊆ Metric.ball (0 : ℂ) B.r) ∧
      Subgroup.closure (Set.range (fun v => (b v).cls)) = ⊤ ∧
      L.Nodup ∧ (∀ v, v ∈ L) ∧ L.Pairwise (fun v w => A.X w.val < A.X v.val) ∧
      via a B.circle a = (L.map (fun v => (b v).cls)).prod ∧
      via a B.infinity a = ((L.map (fun v => (b v).cls)).prod)⁻¹ := by
  obtain ⟨A⟩ := axis_exists V
  obtain ⟨B,hD,hen,hB⟩ := A.large δ D
  obtain ⟨q,-⟩ := join_region isOpen_univ convex_univ (a := o) (b := B.start)
    (by trivial) (by trivial)
  have hx := A.outer_start hB
  obtain ⟨F,hF⟩ := Axis.gap_values hx q
  choose b hb hf using fun v : ↥V => A.small_class hx q F hF (δ v) (hδ v) v
  let f := fun v => (b v).cls
  have h1 : F Finset.univ = 1 := by
    rw [← A.outer_full hB,hF _ hx,Cover.cross_root]
  have gen : Subgroup.closure (Set.range f) = ⊤ := by
    apply Cover.generates hx q
    intro y hy
    rw [← hF y hy]
    exact A.gaps_mem F f hf h1 y.val
  obtain ⟨L,nd,ord,mem,prod⟩ := A.telescopes F f hf Finset.univ
    (fun _ _ => Finset.subset_univ _)
  obtain ⟨a,ha⟩ := A.outer_class hB q F hF
  have hpos : via a B.circle a = (L.map f).prod := ha.trans prod.symm
  refine ⟨b,B,a,A,L,hD,hb,?_,gen,nd,fun v => (mem v).mpr (Finset.mem_univ _),ord,hpos,?_⟩
  · intro v z hz
    rw [Metric.mem_ball,dist_zero_right]
    have hd := (Metric.mem_closedBall.mp hz).trans_lt (hb v)
    rw [dist_eq_norm] at hd
    calc
      ‖z‖ = ‖v.val + (z - v.val)‖ := by rw [add_sub_cancel]
      _ ≤ ‖v.val‖ + ‖z - v.val‖ := norm_add_le _ _
      _ < B.r := (add_lt_add_right hd _).trans (hen v)
  · exact (via_symm a B.circle a).trans (congrArg Inv.inv hpos)

/-- The ordered relation is preserved by every monodromy representation. -/
theorem ordered_image {o : Base V} {b : ∀ v : ↥V, Based o v}
    {B : Outer V} {a : Path o B.start} {L : List ↥V}
    (hgen : Subgroup.closure (Set.range (fun v => (b v).cls)) = ⊤)
    (hinf : via a B.infinity a = ((L.map (fun v => (b v).cls)).prod)⁻¹)
    {G : Type*} [Group G] (ρ : FundamentalGroup (Base V) o →* G) :
    Subgroup.closure (Set.range (fun v => ρ (b v).cls)) = ρ.range ∧
      ρ (via a B.infinity a) = (L.map (fun v => ρ (b v).cls)).prod⁻¹ := by
  refine ⟨image_generated hgen ρ,?_⟩
  rw [hinf,map_inv,map_list_prod,List.map_map]
  rfl

end RPH.Meridian
