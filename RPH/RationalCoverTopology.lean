module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section


/-! A constant finite number of sheets prevents escape of local branches. -/
noncomputable section
namespace RPH.RationalCover

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {f : E → X}

theorem closed_of_constant_fiber [T2Space E] (ho : IsOpenMap f)
    (hf : ∀ x, (f ⁻¹' {x}).Finite)
    (hc : ∀ x y, Nat.card ↥(f ⁻¹' {x}) = Nat.card ↥(f ⁻¹' {y})) :
    IsClosedMap f := by
  intro s hs
  apply isOpen_compl_iff.mp
  refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  let _ : Finite ↥(f ⁻¹' {x}) := hf x
  obtain ⟨U, hu, hd⟩ := (hf x).t2_separation
  refine ⟨⋂ a : f ⁻¹' {x}, f '' (U a ∩ sᶜ), ?_,
    isOpen_iInter_of_finite fun a => ho _ ((hu a).2.inter hs.isOpen_compl),
    Set.mem_iInter.mpr fun a => ⟨a, ⟨(hu a).1, fun h => hx ⟨a, h, a.property⟩⟩, a.property⟩⟩
  intro y hy
  let _ : Finite ↥(f ⁻¹' {y}) := hf y
  choose g hg he using Set.mem_iInter.mp hy
  let u : ↥(f ⁻¹' {x}) → ↥(f ⁻¹' {y}) := fun a => ⟨g a, he a⟩
  have hi : Function.Injective u := by
    intro a b hab
    by_contra hn
    have heq : g a = g b := congrArg Subtype.val hab
    exact Set.disjoint_left.mp (hd a.property b.property (fun h => hn (Subtype.ext h))) (hg a).1 (heq.symm ▸ (hg b).1)
  have hsur := ((Nat.bijective_iff_injective_and_card u).mpr ⟨hi, hc x y⟩).2
  rintro ⟨z, hz, e⟩
  obtain ⟨a, ha⟩ := hsur ⟨z, e⟩
  have eq : g a = z := congrArg Subtype.val ha
  exact (hg a).2 (eq.symm ▸ hz)

theorem covering_of_constant_fiber [T2Space E] (hl : IsLocalHomeomorph f)
    (hf : ∀ x, (f ⁻¹' {x}).Finite)
    (hc : ∀ x y, Nat.card ↥(f ⁻¹' {x}) = Nat.card ↥(f ⁻¹' {y})) :
    IsCoveringMap f := by
  intro x
  refine (closed_of_constant_fiber hl.isOpenMap hf hc).isEvenlyCovered_of_openPartialHomeomorph
    (hf x) fun a _ => ?_
  obtain ⟨e, ha, he⟩ := hl a
  exact ⟨e, ha, he.symm⟩

theorem transitive_of_connected (h : IsCoveringMap f) [PathConnectedSpace E] (x : X) :
    ∀ a b, ∃ g ∈ (h.monodromyPerm x).range, g a = b := by
  intro a b
  let Γ := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath a.val b.val)
  let γ := (Γ.map ⟨f, h.continuous⟩).cast a.property.symm b.property.symm
  refine ⟨h.monodromyPerm x (.of γ), ⟨.of γ, rfl⟩, ?_⟩
  change h.monodromy γ a = b
  apply h.monodromy_eq_of_map_eq Γ
  exact (((Γ.map ⟨f, h.continuous⟩).cast_cast a.property.symm b.property.symm
    a.property b.property).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)).symm

end RPH.RationalCover
