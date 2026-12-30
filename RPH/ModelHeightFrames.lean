module

public import RPH.ModelHeightAdjoin

@[expose] public section


/-! Local coefficients of the generated systems in frames taken from
the same integral sections as the maximum metric. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Projection RPH.Laurent RPH.Series
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

theorem near_generator {X : Scheme.{0}} {H : X.Modules} (setup : Setup) (hh : IsLine H)
    {t : Γ(H,⊤)} {x : X} (ht : Generates H t x trivial) :
    ∃ U : X.Opens, x ∈ U ∧ ∀ y ∈ U, Generates H t y trivial := by
  obtain ⟨U,hU,a,ha⟩ := (setup.line X).frame H hh x
  obtain ⟨b⟩ := (setup.line X).coords H hh
  obtain ⟨r,hr⟩ := Fibre.regular_ratio b a ha t
  refine ⟨X.basicOpen r,(X.mem_basicOpen r _ hU).mpr ?_,?_⟩
  · obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp
      (show germ H a x hU ∈ Submodule.span (O x) {germ H t x trivial} by
        rw [ht]
        exact Submodule.mem_top)
    rw [← hr _ hU,smul_smul] at hs
    have he : s * X.presheaf.germ U x hU r = 1 :=
      Fibre.scalar_unique b a x hU (ha _ _) (hs.trans (one_smul _ _).symm)
    exact ⟨⟨_,s,(mul_comm _ _).trans he,he⟩,rfl⟩
  intro y hy
  have hy' := X.basicOpen_le r hy
  have hu := (X.mem_basicOpen r y hy').mp hy
  change Submodule.span (O y) {germ H t y trivial} = ⊤
  erw [← hr y hy',Submodule.span_singleton_smul_eq hu]
  exact ha y hy'

namespace Cover
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K}
    {P : Split (f.W c) p l} [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω}
    (V : Cover f P ρ η) (M : Arithmetic V.π)
    (F : Family (V.i ≫ M.j) V.ι) (setup : Setup)

abbrev fromFamily (i : F.I) : Γ(pb M.j F.H,⊤) :=
  inverseSection (Iso.refl (pb M.j F.H)) (F.s i)

include setup in
theorem choose_frame (x : V.X) :
    ∃ (U : V.X.Opens) (_ : x ∈ U) (j : F.I),
      ∀ y ∈ U, Generates (pb M.j F.H) (V.fromFamily M F j) y trivial := by
  obtain ⟨j,hj⟩ := F.gen (M.j x)
  have h := pull_generator (Iso.refl (pb M.j F.H)) (F.s j) x trivial hj
  obtain ⟨U,hU,h⟩ := near_generator setup ((setup.line _).pull _ _ F.line) h
  exact ⟨U,hU,j,h⟩

open Fibre
local notation "valOf" => OAI.NumberTheory.Vojta.value
include setup in
theorem frame_values {U : V.X.Opens} (h : supp V.fieldPoint ∈ U)
    (j : F.I) (hj : ∀ y ∈ U, Generates (pb M.j F.H) (V.fromFamily M F j) y trivial) :
    let φ := scalar (evalAt V.fieldPoint) U h
    ∃ v : Γ(V.X,U), φ v * F.w j = 1 ∧ ∀ i, ∃ u : Γ(V.X,U), φ u = φ v * F.w i := by
  let H := pb M.j F.H
  let s := V.fromFamily M F
  obtain ⟨b⟩ := (setup.line _).coords _ ((setup.line _).pull M.j _ F.line)
  let φ := scalar (evalAt V.fieldPoint) U h
  let a (i) := valOf b (s i) V.fieldPoint trivial
  have hj' : a j ≠ 0 := ((setup.fibre b V.fieldPoint).unit (s j) trivial (hj _ h)).ne_zero
  have ht : Generates H (s F.k) (supp V.fieldPoint) trivial :=
    pull_generator (Iso.refl H) (F.s F.k) _ trivial (F.frame _)
  have hk : a F.k ≠ 0 := ((setup.fibre b V.fieldPoint).unit (s F.k) trivial ht).ne_zero
  have hw (i) : a i = F.w i * a F.k := by
    have hr : Ratio (V.fieldPoint ≫ M.j) (F.s F.k) (F.s i) (F.w i) := by
      rw [fieldPoint,Category.assoc]
      exact F.ratio i
    exact (div_eq_iff hk).mp ((hr.inverse (Iso.refl H)).value ht setup b)
  let r : U ⟶ ⊤ := homOfLE le_top
  let t := H.presheaf.map r.op (s j)
  have he (y) (hy : y ∈ U) : germ H t y hy = germ H (s j) y trivial :=
    H.presheaf.germ_res_apply r y hy (s j)
  have hg (y) (hy : y ∈ U) : Generates H t y hy := by
    rw [Generates,he]
    exact hj y hy
  have hc (i) : ∃ z : Γ(V.X,U), a i = φ z * a j := by
    obtain ⟨z,hz⟩ := regular_ratio b t hg (s i)
    refine ⟨z,?_⟩
    change evalAt V.fieldPoint (b _ (germ H (s i) _ trivial)) = _
    rw [← hz _ h,he,map_smul,smul_eq_mul,map_mul]
    rfl
  obtain ⟨v,hv⟩ := hc F.k
  refine ⟨v,?_,?_⟩
  · apply mul_right_cancel₀ hj'
    rw [one_mul,mul_right_comm,mul_comm _ (F.w j),← hv]
    exact (hw j).symm
  intro i
  obtain ⟨u,hu⟩ := hc i
  refine ⟨u,mul_right_cancel₀ hj' ?_⟩
  rw [← hu,hw i,mul_right_comm,← hv,mul_comm]

end Cover
end RPH.ModelHeight
