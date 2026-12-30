module

public import RPH.SimplePrimeEq

@[expose] public section


/-! Refine the paired equations by arithmetic frames. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta MvPolynomial
open RPH.Projection RPH.Laurent RPH.Series RPH.ModelHeight.Fibre
open scoped Classical
open RPH.ModelHeight.Cover RPH.ModelHeight RPH.LogForm
namespace RPH.SimplePrime
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper Family.ft
variable {K E Ω α : Type} [Field K] [NumberField K] [Field E] [Field Ω] [Fintype α]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K}
    {P : Split (f.W c) p l} [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω}
    (V : Cover f P ρ η) (M : Arithmetic V.π) (F : ModelHeight.Family (V.i ≫ M.j) V.ι)
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))

theorem twin_corrected_open [Algebra K E] [Algebra E Ω] [IsScalarTower E (RingOf E f.s l) Ω]
    (hρ : ρ = algebraMap K E) {x : α → E}
    (u : α → F.I) (hu : ∀ j : α, F.w (u j) = algebraMap E Ω (x j))
    (T : Finset (BaseForm K x)) (m : ℕ)
    (D : V.Correction M F (BaseForm.aggregate T m).order (aeval x (BaseForm.aggregate T m).P))
    (U : V.X.Opens) (φ : Γ(V.X,U) →+* Ω)
    (hφ : let _ := φ.toAlgebra
          IsFractionRing Γ(V.X,U) Ω)
    (B : V.Coefficients M F U φ) (A : V.Coefficients M D.G U φ)
    (g : K →+* Γ(V.X,U)) (hg : ∀ c, φ (g c) = algebraMap E Ω (algebraMap K E c))
    (e : Ω) (w q δ : Γ(V.X,U))
    (hq : φ q = e * φ (w^m * (∏ b ∈ T, BaseForm.localValue g (B.coeff ∘ u)
      (fun _ => B.coeff F.k) b) ^ m * δ^m)) :
    ∃ q' : Γ(V.X,U), φ q' = e * φ (w^m * A.coeff D.j * δ^m) := by
  let _ := φ.toAlgebra
  have : IsFractionRing Γ(V.X,U) Ω := hφ
  have hk : κ₀ = algebraMap E Ω :=
    (IsScalarTower.algebraMap_eq E (RingOf E f.s l) Ω).symm
  have hv (i) : φ ((B.coeff ∘ u) i) = φ (B.coeff F.k) * algebraMap E Ω (x i) := by
    rw [Function.comp_apply,B.ratio,hu]
  obtain ⟨r,hr⟩ := D.powers B.j
  have hc := A.ratio D.j
  rw [D.coeff,DFunLike.congr_fun hρ D.z,hk] at hc
  have he := A.ratio r
  rw [hr] at he
  exact BaseForm.replacement g _ _ hg hv T m D.z (F.w B.j) e (by rw [B.one]; exact isUnit_one)
    (B.ratio B.j) hc he hq

variable [Algebra K E] [Algebra E Ω] [Algebra K Ω]
variable {V M F} (L : ∀ y, LocalData V y) (σ : V.X.functionField ≃+* Ω) (Y : Extra V)
attribute [local instance] PoleChart.inhabited

variable {n : ℕ} {e : E} (D : V.Correction M F n e) (m : ℕ)

structure CorrectedTwin where
  P : PoleChart M F L σ
  A : V.Coefficients M D.G P.U (inField σ P.U)
  w : Γ(V.X,P.U)
  q : Γ(V.X,P.U)
  hw : inField σ P.U w = P.e
  δ : Γ(V.X,P.U)
  hd : ∀ z (h : z ∈ P.U), idealAt Y.D z = Ideal.span {V.X.presheaf.germ P.U z h δ}
  hq : inField σ P.U q = η * inField σ P.U (δ * (w ^ m * A.coeff D.j * P.δ ^ m))

variable {L σ Y} [IsScalarTower K E Ω] [IsScalarTower E (RingOf E f.s l) Ω]
    {x : α → E} {u : α → F.I}

def TwinEq.form (J : TwinEq M F L σ Y u x) := BaseForm.aggregate J.s J.m

set_option maxHeartbeats 950000 in
theorem corrected_twin_at (hu : ∀ j : α, F.w (u j) = algebraMap E Ω (x j))
    (hσ : Compatible V σ) (hρ : ρ = algebraMap K E) (setup : Setup)
    (J : TwinEq M F L σ Y u x)
    (H : V.Correction M F J.form.order (MvPolynomial.aeval x J.form.P))
    (y : V.X) : ∃ Z : CorrectedTwin L σ Y H J.m, y ∈ Z.P.U := by
  obtain ⟨W₀,hW,hy⟩ := J.cover y
  let i : J.T := ⟨W₀,hW⟩
  let W := W₀.W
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
  let e := η * inField σ W.U W₀.δ
  have eq : inField σ U (r (J.q i)) = e * inField σ U
      ((r (J.w i)) ^ J.m * (∏ b ∈ J.s, (show Γ(V.X,U) from P.base u b)) ^ J.m * (r W.δ) ^ J.m) := by
    have hbase (b : BaseForm K x) : P.base u b = r (W.base u b) := W.restrict_base t ha u b
    simp only [hbase,← map_prod,← map_pow,← map_mul]
    exact (field_restrict σ t _).trans ((J.eq i).2.trans
      (congrArg (e * ·) (field_restrict σ t _).symm))
  obtain ⟨q,hq⟩ := twin_corrected_open V M F hρ u hu J.s J.m H U (inField σ U)
    (fraction_affine σ ha) P.B A (constants V U) hg e (r (J.w i)) (r (J.q i)) (r W.δ) eq
  refine ⟨⟨P,A,r (J.w i),q,he,r W₀.δ,?_,?_⟩,h⟩
  · intro z hz
    change idealAt Y.D z = Ideal.span {V.X.presheaf.germ U z hz (V.X.presheaf.map t.op W₀.δ)}
    erw [V.X.presheaf.germ_res_apply t z hz W₀.δ]
    exact W₀.hd _ _
  · change inField σ U q = η * inField σ U (r W₀.δ *
      (r (J.w i) ^ J.m * A.coeff H.j * r W.δ ^ J.m))
    erw [hq,map_mul (inField σ U) (r W₀.δ),field_restrict σ t]
    exact mul_assoc _ _ _

end RPH.SimplePrime
