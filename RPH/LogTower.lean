module

public import RPH.LogGeneric

@[expose] public section


/-! The base coordinates and the relative coordinates together span the
absolute differentials. Generic independence then gives a local basis. -/
noncomputable section
open Module KaehlerDifferential
namespace RPH.LogForm
variable {K E A L α β ι : Type} [Field K] [CharZero K] [Field E] [CommRing A] [Field L]
    [Algebra K E] [Algebra E A] [Algebra K A] [IsScalarTower K E A]

theorem tower_span [Fintype α] [Fintype β] {x : α → E} (hx : IsTranscendenceBasis K x)
    {y : β → A} (b : Basis β A (KaehlerDifferential E A)) (hb : ∀ i, b i = D E A (y i)) :
    Submodule.span A (Set.range (D K A ∘ Sum.elim (algebraMap E A ∘ x) y)) = ⊤ := by
  obtain ⟨d,hd⟩ := differential_basis hx
  let V := Submodule.span A (Set.range (D K A ∘ Sum.elim (algebraMap E A ∘ x) y))
  let g := KaehlerDifferential.map K E A A
  refine top_unique fun ω _ => ?_
  let q := ∑ i, b.repr (g ω) i • D K A (y i)
  have hq : q ∈ V :=
    V.sum_mem (fun i _ => V.smul_mem _ (Submodule.subset_span ⟨.inr i,rfl⟩))
  have hq' : g (ω - q) = 0 := by
    rw [map_sub,sub_eq_zero]
    unfold q
    rw [map_sum]
    refine (b.sum_repr _).symm.trans (Finset.sum_congr rfl ?_)
    intro i _
    rw [hb,map_smul,map_D]
    rfl
  obtain ⟨z,hz⟩ := (exact_mapBaseChange_map K E A (ω - q)).mp hq'
  have hv : ω - q ∈ V := by
    rw [← hz,← (d.baseChange A).sum_repr z,map_sum]
    apply V.sum_mem
    intro i _
    rw [map_smul,Basis.baseChange_apply,hd,mapBaseChange_tmul,one_smul,map_D]
    exact V.smul_mem _ (Submodule.subset_span ⟨.inl i,rfl⟩)
  exact sub_add_cancel ω q ▸ V.add_mem hv hq

variable [Algebra K L] [Algebra A L] [IsScalarTower K A L]
omit [Algebra K E] [Algebra E A] [IsScalarTower K E A] in
theorem basis_from_generic (x : ι → A) (h : Submodule.span A (Set.range (D K A ∘ x)) = ⊤)
    (hi : Function.Injective (algebraMap A L))
    (hx : IsTranscendenceBasis K (algebraMap A L ∘ x)) :
    ∃ b : Basis ι A (KaehlerDifferential K A), ∀ i, b i = D K A (x i) := by
  obtain ⟨d,hd⟩ := differential_basis hx
  have hli : LinearIndependent A (D K A ∘ x) := by
    rw [linearIndependent_iff']
    intro s f hf i hi'
    have he : ∑ j ∈ s, algebraMap A L (f j) • d j = 0 := by
      apply Eq.trans _ (congrArg (KaehlerDifferential.map K K A L) hf |>.trans (map_zero _))
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul,hd,IsScalarTower.algebraMap_smul,Function.comp_apply,Function.comp_apply,map_D]
    apply hi
    rw [map_zero]
    exact (linearIndependent_iff'.mp d.linearIndependent s (algebraMap A L ∘ f) he i hi')
  refine ⟨Basis.mk hli h.ge,fun i => ?_⟩
  rw [Basis.mk_apply]
  rfl

end RPH.LogForm
