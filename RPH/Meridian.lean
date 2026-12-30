module

public import RPH.MeridianCircle

@[expose] public section


/-! A simultaneous choice of small positive meridians which generate the
fundamental group and hence every permutation image. -/
noncomputable section
open Set FundamentalGroup
open scoped Classical
namespace RPH.Meridian

variable {V : Finset ℂ} {v : ↥V} {o x : Base V} {S : Set ℂ}
variable {δ : ↥V → ℝ}

def Small (o : Base V) (δ : ↥V → ℝ) (v : ↥V) := {b : Based o v // b.radius.r < δ v}

/-- Loops in a region are read at the fixed origin via the given path. The
choices for the region are made before the subgroup is quantified. -/
def Generates (a : Path o x) (S : Set ℂ) (δ : ↥V → ℝ) : Prop :=
  ∃ b : ∀ v : ↥V, v.val ∈ S → Small o δ v,
    ∀ K : Subgroup (FundamentalGroup (Base V) o),
      (∀ v h, (b v h).val.cls ∈ K) → AllLoops K a (region V S)

theorem Generates.zero (hc : Convex ℝ S) (hx : x ∈ region V S)
    (a : Path o x) (he : ∀ z ∈ S, z ∉ V) : Generates a S δ := by
  exact ⟨fun v h => False.elim (he _ h v.property), fun K _ => empty_loops hc he hx a K⟩

theorem small_ball (ho : IsOpen S) (hv : v.val ∈ S) (hd : 0 < δ v)
    (he : ∀ z ∈ S, z ∈ V → z = v.val) :
    ∃ R : Radius v, R.r < δ v ∧ Metric.closedBall v.val R.r ⊆ S := by
  obtain ⟨ε,hε,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hv)
  obtain ⟨r,hr,h⟩ := exists_between (lt_min hε hd)
  have sub : Metric.closedBall v.val r ⊆ S :=
    (Metric.closedBall_subset_closedBall (lt_min_iff.mp h).1.le).trans hball
  have sep (w : ℂ) (hw : w ∈ V) (hne : w ≠ v.val) : r < dist w v.val := by
    exact lt_of_not_ge fun hle => hne (he _ (sub (Metric.mem_closedBall.mpr hle)) hw)
  exact ⟨⟨r,hr,sep⟩,(lt_min_iff.mp h).2,sub⟩

theorem Generates.one (ho : IsOpen S) (hc : Convex ℝ S) (hx : x ∈ region V S)
    (a : Path o x) (hv : v.val ∈ S) (hd : 0 < δ v)
    (he : ∀ z ∈ S, z ∈ V → z = v.val) : Generates a S δ := by
  obtain ⟨R,hR,hsub⟩ := small_ball ho hv hd he
  obtain ⟨q,hq⟩ := join_region ho hc hx (R.start_mem hsub)
  let b : Small o δ v := ⟨⟨R,a.trans q⟩,hR⟩
  have eq (w : ↥V) (hw : w.val ∈ S) : v = w := Subtype.ext (he _ hw w.property).symm
  let f (w : ↥V) (hw : w.val ∈ S) : Small o δ w := (eq w hw) ▸ b
  refine ⟨f,fun K hK => AllLoops.change q hq (R.all hc he hsub _ ?_)⟩
  have e : f v hv = b := by simp [f]
  have h := hK v hv
  rw [e] at h
  exact h

theorem Generates.cut (a : Path o x) (C : Cut V S) (q : Path x C.point)
    (hq : range q ⊆ region V S) (hl : Generates (a.trans q) C.left δ)
    (hr : Generates (a.trans q) C.right δ) : Generates a S δ := by
  obtain ⟨l,hl⟩ := hl
  obtain ⟨r,hr⟩ := hr
  have right (v : ↥V) (h : v.val ∈ S) (hn : v.val ∉ C.left) : v.val ∈ C.right := by
    rw [← C.union_eq] at h
    exact h.resolve_left hn
  let b (v : ↥V) (h : v.val ∈ S) :=
    if e : v.val ∈ C.left then l v e else r v (right v h e)
  refine ⟨b,fun K hK => AllLoops.change q hq (C.glue _ (hl K ?_) (hr K ?_))⟩
  · intro v hv
    have hs : v.val ∈ S := by rw [← C.union_eq]; exact Or.inl hv
    simpa only [b,dite_eq_left hv] using hK v hs
  · intro v hv
    have hs : v.val ∈ S := by rw [← C.union_eq]; exact Or.inr hv
    have hn : v.val ∉ C.left := fun h => C.clear _ v.property h hv
    simpa only [b,dite_eq_right hn] using hK v hs

theorem generates_region (hd : ∀ v, 0 < δ v) (ho : IsOpen S) (hc : Convex ℝ S)
    (hx : x ∈ region V S) (a : Path o x) : Generates a S δ := by
  generalize hn : (marks V S).card = n
  induction n using Nat.strong_induction_on generalizing S x with
  | h n ih =>
    by_cases h : 1 < (marks V S).card
    · obtain ⟨z,hz,w,hw,hnz⟩ := Finset.one_lt_card.mp h
      obtain ⟨C⟩ := exists_cut ho hc hz hw hnz
      have hp : C.point ∈ region V S := by
        change C.point.val ∈ S
        exact C.union_eq.subset (Or.inl C.common.1)
      obtain ⟨q,hq⟩ := join_region ho hc hx hp
      subst n
      exact Generates.cut a C q hq
        (ih _ C.smaller_left C.open_left C.convex_left C.common.1 (a.trans q) rfl)
        (ih _ C.smaller_right C.open_right C.convex_right C.common.2 (a.trans q) rfl)
    · by_cases hne : (marks V S).Nonempty
      · obtain ⟨z,hz⟩ := hne
        let v : ↥V := ⟨z,(mem_marks.mp hz).1⟩
        exact Generates.one ho hc hx a (mem_marks.mp hz).2 (hd v) fun w hw hV =>
          Finset.card_le_one_iff.mp (not_lt.mp h) (mem_marks.mpr ⟨hV,hw⟩) hz
      · exact Generates.zero hc hx a fun z hz hV => hne ⟨z,mem_marks.mpr ⟨hV,hz⟩⟩

/-- Given any positive radius bounds and a common origin, one can choose the
radii and the stems together to obtain a generating system. -/
theorem exists_generators (o : Base V) (δ : ↥V → ℝ) (hδ : ∀ v, 0 < δ v) :
    ∃ b : ∀ v : ↥V, Based o v, (∀ v, (b v).radius.r < δ v) ∧
      Subgroup.closure (Set.range (fun v => (b v).cls)) = ⊤ := by
  obtain ⟨b,hb⟩ := generates_region hδ isOpen_univ convex_univ
    (show o ∈ region V univ from trivial) (Path.refl o)
  let f (v : ↥V) := (b v trivial).val
  let K := Subgroup.closure (Set.range (fun v => (f v).cls))
  have hh : AllLoops K (.refl o) (region V univ) := hb K fun v _ =>
    Subgroup.subset_closure (mem_range_self v)
  refine ⟨f, fun v => (b v trivial).property, top_unique ?_⟩
  intro g _
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  have e : fromPath (.mk p) = g := congrArg fromPath hp
  rw [← e, ← via_id]
  exact hh p (fun _ _ => trivial)

/-- The same choice generates the image of every representation. -/
theorem image_generated {b : ∀ v : ↥V, Based o v}
    (h : Subgroup.closure (Set.range (fun v => (b v).cls)) = ⊤)
    {G : Type*} [Group G] (ρ : FundamentalGroup (Base V) o →* G) :
    Subgroup.closure (Set.range (fun v => ρ (b v).cls)) = ρ.range := by
  have hh := MonoidHom.map_closure ρ (Set.range (fun v => (b v).cls))
  rw [h, Subgroup.map_top, ← Set.range_comp] at hh
  exact hh.symm

theorem exists_permutation_generators (o : Base V) (δ : ↥V → ℝ) (hδ : ∀ v, 0 < δ v) :
    ∃ b : ∀ v : ↥V, Based o v, (∀ v, (b v).radius.r < δ v) ∧
      ∀ {A : Type*} [Finite A] (ρ : FundamentalGroup (Base V) o →* Equiv.Perm A),
        Subgroup.closure (Set.range (fun v => ρ (b v).cls)) = ρ.range := by
  obtain ⟨b,hb,hg⟩ := exists_generators o δ hδ
  exact ⟨b,hb,fun {_} _ ρ => image_generated hg ρ⟩

end RPH.Meridian
