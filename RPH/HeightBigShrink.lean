module

public import RPH.HeightBigFrameApply
public import RPH.ModelHeightRefine

@[expose] public section


/-! A frame need only be specified at the generic point. We can shrink
the affine chart once for any finite number of line bundles. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Projection RPH.Laurent RPH.Series
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
local notation "valOf" => OAI.NumberTheory.Vojta.value

theorem Fibre.generates_near {X : Scheme.{0}} {H : X.Modules} {F : Type} [Field F]
    (setup : Setup) (hh : IsLine H) (b : StalkCoordinates H) (t : Γ(H,⊤))
    (x : sp F ⟶ X) (h : valOf b t x trivial ≠ 0) :
    ∃ U : X.Opens, supp x ∈ U ∧ ∀ y ∈ U, Generates H t y trivial := by
  obtain ⟨U,hU,s,hs⟩ := (setup.line X).frame H hh (supp x)
  obtain ⟨r,hr⟩ := regular_ratio b s hs t
  refine ⟨X.basicOpen r, (X.mem_basicOpen r _ hU).mpr ?_, ?_⟩
  · apply isUnit_of_map_unit (Scheme.stalkClosedPointTo x).hom
    apply isUnit_iff_ne_zero.mpr
    intro he
    apply h
    change (Scheme.stalkClosedPointTo x).hom (b _ (germ H t (supp x) trivial)) = 0
    rw [← hr _ hU,map_smul,smul_eq_mul,map_mul,he,zero_mul]
  intro y hy
  have hy' := X.basicOpen_le r hy
  have hu := (X.mem_basicOpen r y hy').mp hy
  change Submodule.span (O y) {germ H t y trivial} = ⊤
  erw [← hr y hy',Submodule.span_singleton_smul_eq hu]
  exact hs y hy'

namespace Cover
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {K E Ω I T : Type} [Field K] [NumberField K] [Field E] [Field Ω] [Field T]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω}
variable (V : Cover f P ρ η) {H : V.X.Modules}

theorem fieldPoint_localize (r : V.R) (hr : r ≠ 0) :
    (V.localize r hr).fieldPoint = V.fieldPoint := by
  change spMap (localize_embedding V.ι V.inj r hr).choose ≫ restrictChart r ≫ V.i =
    spMap V.ι ≫ V.i
  rw [← Category.assoc,restrictChart,spMap,spMap,← Spec.map_comp,← CommRingCat.ofHom_comp]
  exact congrArg (fun i : V.R →+* Ω => spMap i ≫ V.i)
    (RingHom.ext (localize_embedding V.ι V.inj r hr).choose_spec.2)

theorem shrink_into (U : V.X.Opens) (hU : supp V.fieldPoint ∈ U) :
    ∃ (r : V.R) (hr : r ≠ 0), ∀ x, (V.localize r hr).i x ∈ U := by
  have hn : (U : Set V.X)ᶜ ≠ Set.univ := by
    intro h
    exact (show supp V.fieldPoint ∈ (U : Set V.X)ᶜ from h.symm ▸ Set.mem_univ _) hU
  obtain ⟨r,hr,h⟩ := Model.pull_closed V.i _ U.isOpen.isClosed_compl hn
  refine ⟨r,hr,fun x => ?_⟩
  by_contra hx
  have hm := h (restrictChart r x) hx
  have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away r) r
  exact (show PrimeSpectrum (Localization.Away r) from x).isPrime.ne_top
    (Ideal.eq_top_of_isUnit_mem _ hm hu)

def IntegralNear (d : Metric V.π H) (j : T →+* Ω) : Prop :=
  ∃ U : V.X.Opens, supp V.fieldPoint ∈ U ∧ ∀ (r : V.R) (hr : r ≠ 0),
    (∀ x, (V.localize r hr).i x ∈ U) →
    IntegralGenerators (V.localize r hr).i (V.localize r hr).hi (V.localize r hr).ι d j

theorem integral_near [Fintype I] (setup : Setup) (hh : IsLine H)
    (d : Metric V.π H) (s : I → Γ(d.m.ext,⊤)) (c₀ : ℝ)
    (hc : 0 < c₀) (hgen : ∀ y : d.m.Y, ∃ k, Generates d.m.ext (s k) y trivial)
    (hlow : d.lower s c₀) (j : I)
    (ht : valOf d.b (restrictSection d.m (s j)) V.fieldPoint (by simp) ≠ 0)
    (ι : T →+* Ω) (hg : ∀ i, ∃ w, ι w =
      valOf d.b (restrictSection d.m (s i)) V.fieldPoint (by simp) /
      valOf d.b (restrictSection d.m (s j)) V.fieldPoint (by simp)) :
    V.IntegralNear d ι := by
  obtain ⟨U,hU,h⟩ := Fibre.generates_near setup hh d.b (restrictSection d.m (s j))
    V.fieldPoint ht
  refine ⟨U,hU,fun r hr hR => ?_⟩
  obtain ⟨g,hj,he,hval⟩ := (V.localize r hr).integral_of_frame setup d s j
    (fun x => h _ (hR x))
  refine ⟨I,inferInstance,s,g,c₀,hc,hgen,hlow,fun i => ?_,⟨j,hj⟩,fun y => hval K y⟩
  rw [← he,fieldPoint_localize]
  exact hg i

local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))

theorem big_and_integral_near [Fintype I] (setup : Setup) (hh : IsLine H)
    (W : Finset Ω)
    (hw : let _ := (RingHom.comp κ₀ ρ).toAlgebra
          Algebra.IsAlgebraic (IntermediateField.adjoin K (↑W : Set Ω)) Ω)
    (d : Metric V.π H) (s : I → Γ(d.m.ext,⊤)) (c₀ : ℝ)
    (hc : 0 < c₀) (hgen : ∀ y : d.m.Y, ∃ k, Generates d.m.ext (s k) y trivial)
    (hlow : d.lower s c₀) (j : I)
    (ht : valOf d.b (restrictSection d.m (s j)) V.fieldPoint (by simp) ≠ 0)
    (hg : ∀ w ∈ W, ∃ i, valOf d.b (restrictSection d.m (s i)) V.fieldPoint (by simp) /
        valOf d.b (restrictSection d.m (s j)) V.fieldPoint (by simp) = w) :
    Big V.π H ∧ V.IntegralNear d (RingHom.id Ω) := by
  refine ⟨V.big_of_generating_ratios setup hh W hw d.b (restrictSection d.m (s j)) ht ?_,
    V.integral_near setup hh d s c₀ hc hgen hlow j ht _ (fun _ => ⟨_,rfl⟩)⟩
  intro w hW
  obtain ⟨i,hi⟩ := hg w hW
  exact ⟨_,hi⟩

theorem integral_three {B A : V.X.Modules}
    (b : Metric V.π B) (e : Metric V.π A) (d : Metric V.π H)
    (hb : V.IntegralNear b κ₀) (he : V.IntegralNear e κ₀)
    (hd : V.IntegralNear d (RingHom.id Ω)) (U : V.X.Opens) (hU : supp V.fieldPoint ∈ U) :
    ∃ (r : V.R) (hr : r ≠ 0), (∀ x, (V.localize r hr).i x ∈ U) ∧
      IntegralGenerators (V.localize r hr).i (V.localize r hr).hi (V.localize r hr).ι b κ₀ ∧
      IntegralGenerators (V.localize r hr).i (V.localize r hr).hi (V.localize r hr).ι e κ₀ ∧
      IntegralGenerators (V.localize r hr).i (V.localize r hr).hi (V.localize r hr).ι d
        (RingHom.id Ω) := by
  obtain ⟨Z,hZ,hb⟩ := hb
  obtain ⟨Y,hY,he⟩ := he
  obtain ⟨T,hT,hd⟩ := hd
  obtain ⟨r,hr,h⟩ := V.shrink_into (U ⊓ Z ⊓ Y ⊓ T) ⟨⟨⟨hU,hZ⟩,hY⟩,hT⟩
  exact ⟨r,hr,fun x => (h x).1.1.1,hb r hr (fun x => (h x).1.1.2),
    he r hr (fun x => (h x).1.2),hd r hr (fun x => (h x).2)⟩

end Cover
end RPH.ModelHeight
