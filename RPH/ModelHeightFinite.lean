module

public import RPH.ModelHeightArch
public import RPH.ModelHeightExtension

@[expose] public section


/-! The integral frames on a common model control both metrics at a
fixed finite place on the same open of the generic fibre. -/
noncomputable section
open Filter CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Projection RPH.Laurent RPH.LogForm RPH.ModelHeight.Bounded RPH.Moving
open scoped Classical Topology
namespace RPH.ModelHeight.Cover
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    {H : V.X.Modules} (d : Metric V.π H)
    (x : ℕ → Pt V.π K) (y : V.X) (T : Finset (FinitePlace K))
local notation "valOf" => OAI.NumberTheory.Vojta.value
variable {B : V.X.Modules} (b : Metric V.π B)

theorem arithmetic_control (setup : Setup) (hl : IsLine H)
    (w : ↥T) (N : Arithmetic V.π) (g : N.Y ⟶ d.m.Y) (hg : N.j ≫ g = d.m.j)
    (u : ℕ → (sp (Ov w.val.maximalIdeal) ⟶ N.Y)) (hu : ∀ n, N.Extends (x n) w.val (u n))
    (z : N.Y) (hz : Tendsto (fun n => supp (u n)) atInfinity (𝓝 z)) :
    ∃ U : N.Y.Opens, z ∈ U ∧ ∀ y : V.X, N.j y ∈ U → FrameControl d x y T (.inr w) := by
  obtain ⟨W,hw,t,ht⟩ := (setup.line _).frame d.m.ext d.m.line (g z)
  refine ⟨g ⁻¹ᵁ W,hw,fun y hy => ?_⟩
  have hW : d.m.j y ∈ W := by
    rw [← hg]
    exact hy
  have : Nonempty (d.m.j ⁻¹ᵁ W) := ⟨⟨y,hW⟩⟩
  let A : RationalFrame (V := V) (H := H) :=
    ⟨d.m.j ⁻¹ᵁ W,field_mem _,restrictSection d.m t,
      fun z hz => pull_generator d.m.ident t z hz (ht _ hz)⟩
  refine ⟨A,hW,1,one_pos,?_⟩
  have he : ∀ᶠ n in atInfinity, supp (u n) ∈ g ⁻¹ᵁ W :=
    hz.eventually ((g ⁻¹ᵁ W).isOpen.eventually_mem hw)
  filter_upwards [he] with n hn
  have he' : OAI.NumberTheory.Vojta.Extends d.m (x n) w.val.maximalIdeal (u n ≫ g) := by
    unfold OAI.NumberTheory.Vojta.Extends
    rw [← Category.assoc,hu,Category.assoc,Category.assoc,hg]
  obtain ⟨hp,_⟩ := extension_lift d.m.j (x n).val w.val (u n ≫ g) he' W hn
  refine ⟨hp,fun r hr => ?_⟩
  have h : d.Equation (x n) r w.val (r / A.value d (x n) hp) :=
    ⟨u n ≫ g,he',W,hn,t,ht,hp,rfl⟩
  obtain ⟨h₁,h₂⟩ := d.equation_log _ _ setup hl hr _ h
  change Real.exp (-d.finite (x n) r w.val) ≤ 1 * w.val (r / A.value d (x n) hp)
  rw [h₂,neg_neg,Real.exp_log h₁,one_mul]

theorem finite_control (setup : Setup) (hl : IsLine H) (hb : IsLine B) (w : ↥T) :
    ∃ y : V.X, Around w.val.val (fun n => (x n).val) y ∧
      FrameControl d x y T (.inr w) ∧ FrameControl b x y T (.inr w) := by
  obtain ⟨N,g,i,hg,hi⟩ := relative_model d b
  choose u hu using fun n => N.extension setup (x n) w.val
  have : IsProper N.base := N.proper
  have := QuasiCompact.compactSpace_of_compactSpace N.base
  let z := ((hyperfilter ℕ).map (fun n => supp (u n))).lim
  have hz : Tendsto (fun n => supp (u n)) atInfinity (𝓝 z) :=
    Ultrafilter.le_nhds_lim _
  obtain ⟨U,hU,h⟩ := arithmetic_control d x T setup hl w N g hg u hu z hz
  obtain ⟨W,hW,h'⟩ := arithmetic_control b x T setup hb w N i hi u hu z hz
  obtain ⟨A,hA,ha,huw⟩ := exists_isAffineOpen_mem_and_subset (X := N.Y) (U := U ⊓ W)
    (x := z) ⟨hU,hW⟩
  obtain ⟨y,hy,hy'⟩ := center_above N x w.val u hu hA (hz.eventually (A.isOpen.eventually_mem ha))
  exact ⟨y,hy',h y (huw hy).1,h' y (huw hy).2⟩

end RPH.ModelHeight.Cover
