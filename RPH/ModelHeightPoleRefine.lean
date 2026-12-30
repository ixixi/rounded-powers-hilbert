module

public import RPH.ModelHeightPoleRestrict
public import RPH.ModelHeightPoleEq

@[expose] public section


/-! Regular pole equations on a finite refinement by frames of the actual
arithmetic correction. All opens use the same integral section. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.ModelHeight.Fibre RPH.Projection RPH.Laurent RPH.LogForm
open RPH.DivisorOrder RPH.Series
open scoped Classical
namespace RPH.ModelHeight.Cover
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper Family.ft
variable {K E Ω α : Type} [Field K] [NumberField K] [Field E] [Field Ω] [Fintype α]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    [Algebra K E] [Algebra E Ω] [Algebra K Ω]
    {M : Arithmetic V.π} {F : Family (V.i ≫ M.j) V.ι}
    (L : ∀ y, LocalData V y) (σ : V.X.functionField ≃+* Ω)

attribute [local instance] PoleChart.inhabited

variable {n : ℕ} {e : E} (D : V.Correction M F n e) (m : ℕ)

structure CorrectedChart where
  P : PoleChart M F L σ
  A : V.Coefficients M D.G P.U (inField σ P.U)
  w : Γ(V.X,P.U)
  q : Γ(V.X,P.U)
  hw : inField σ P.U w = P.e
  hq : inField σ P.U q = η * inField σ P.U (w ^ m * A.coeff D.j * P.δ ^ m)

variable {L σ} [IsScalarTower K E Ω] [IsScalarTower E (RingOf E f.s l) Ω]
    {x : α → E} {u : α → F.I}

def PoleEq.form (J : PoleEq M F L σ u x) := BaseForm.aggregate J.s J.m

set_option maxHeartbeats 950000 in
theorem corrected_chart_at (hu : ∀ j : α, F.w (u j) = algebraMap E Ω (x j))
    (hσ : Compatible V σ) (hρ : ρ = algebraMap K E) (setup : Setup)
    (J : PoleEq M F L σ u x)
    (H : V.Correction M F J.form.order (MvPolynomial.aeval x J.form.P))
    (y : V.X) : ∃ Z : CorrectedChart L σ H J.m, y ∈ Z.P.U := by
  obtain ⟨W,hW,hy⟩ := J.cover y
  let i : J.T := ⟨W,hW⟩
  obtain ⟨Z,hZ,j,hj⟩ := V.choose_frame M H.G setup y
  obtain ⟨U,ha,h,hsub⟩ := exists_isAffineOpen_mem_and_subset (X := V.X)
    (x := y) (U := W.U ⊓ Z) ⟨hy,hZ⟩
  have : Nonempty U := ⟨⟨y,h⟩⟩
  let t : U ⟶ W.U := homOfLE (hsub.trans inf_le_left)
  let r := (V.X.presheaf.map t.op).hom
  let P := W.restrict t ha
  obtain ⟨A⟩ := V.coefficients M H.G U (inField σ U) setup (field_mem U)
    (RingHom.ext (hσ U _)) j (fun z hz => hj z (hsub hz).2)
  have he : inField σ U (r (J.w i)) = W.e :=
    (field_restrict σ t _).trans (J.eq i).1
  have hg (c : K) : inField σ U (constants V U c) = algebraMap E Ω (algebraMap K E c) :=
    (hσ U (field_mem U) _).trans (constants_at_field U hρ _ c)
  have eq : inField σ U (r (J.q i)) = η * inField σ U
      ((r (J.w i)) ^ J.m * (∏ b ∈ J.s, (show Γ(V.X,U) from P.base u b)) ^ J.m * (r W.δ) ^ J.m) := by
    have hbase (b : BaseForm K x) : P.base u b = r (W.base u b) := W.restrict_base t ha u b
    simp only [hbase,← map_prod,← map_pow,← map_mul]
    exact (field_restrict σ t _).trans ((J.eq i).2.trans
      (congrArg (η * ·) (field_restrict σ t _).symm))
  obtain ⟨q,hq⟩ := V.corrected_open M F hρ u hu J.s J.m H U (inField σ U)
    (fraction_affine σ ha) P.B A (constants V U) hg (r (J.w i)) (r (J.q i)) (r W.δ) eq
  exact ⟨⟨P,A,r (J.w i),q,he,hq⟩,h⟩

theorem corrected_charts (hu : ∀ j : α, F.w (u j) = algebraMap E Ω (x j))
    (hσ : Compatible V σ) (hρ : ρ = algebraMap K E) (setup : Setup)
    (J : PoleEq M F L σ u x)
    (H : V.Correction M F J.form.order (MvPolynomial.aeval x J.form.P)) :
    ∃ T : Finset (CorrectedChart L σ H J.m), ∀ y : V.X, ∃ W ∈ T, y ∈ W.P.U := by
  have := QuasiCompact.compactSpace_of_compactSpace V.π
  let a := fun W : CorrectedChart L σ H J.m => (W.P.U : Set V.X)
  have hc : Set.univ ⊆ ⋃ W, a W := fun y _ =>
    Set.mem_iUnion.mpr (corrected_chart_at hu hσ hρ setup J H y)
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover a (fun W => W.P.U.isOpen) hc
  refine ⟨T,fun y => ?_⟩
  obtain ⟨W,hw⟩ := Set.mem_iUnion.mp (hT (Set.mem_univ y))
  obtain ⟨hW,h⟩ := Set.mem_iUnion.mp hw
  exact ⟨W,hW,h⟩

end RPH.ModelHeight.Cover
