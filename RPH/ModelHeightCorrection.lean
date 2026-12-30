module

public import RPH.ModelHeightLocalFrame
public import RPH.ModelHeightVertical
public import RPH.HeightBigGlueCoordinates

@[expose] public section


/-! A vertical pole correction on the original integral model. The
section has norm at most one and a multiple of the required local
equation on every open carrying frames from the generating families. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta MvPolynomial
open RPH.Projection RPH.Laurent RPH.Series RPH.ModelHeight.Fibre
open scoped Classical
namespace RPH.ModelHeight.Cover
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper Family.ft
variable {K E Ω α : Type} [Field K] [NumberField K] [Field E] [Field Ω] [Fintype α]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K}
    {P : Split (f.W c) p l} [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω}
    (V : Cover f P ρ η) (M : Arithmetic V.π) (F : Family (V.i ≫ M.j) V.ι)
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))

structure Correction (n : ℕ) (e : E) where
  G : Family (V.i ≫ M.j) V.ι
  d : Metric V.π (pb M.j G.H)
  j : G.I
  generated : V.IntegralNear d κ₀
  controlled : V.Controlled d (V.fromFamily M G j)
  z : K
  nz : z ≠ 0
  coeff : G.w j = κ₀ (ρ z * e)
  powers : ∀ i, G.Has (F.w i ^ n)

theorem correction (setup : Setup) (hF : F.Over κ₀) (x : α → E)
    (hx : ∀ j, F.Has (κ₀ (x j))) :
    let _ := ρ.toAlgebra
    ∀ b : BaseForm K x, Nonempty (V.Correction M F b.order (aeval x b.P)) := by
  intro _ b
  obtain ⟨G,z,hz,hG,⟨j,hj⟩,hp⟩ := V.arithmetic_form M F setup hF x hx b b.order
  have hn : G.w j ≠ 0 := by
    rw [hj]
    exact (map_ne_zero _).mpr (mul_ne_zero ((map_ne_zero _).mpr hz) b.nz)
  obtain ⟨d,hi,hc⟩ := V.selected M G setup hG j hn
  exact ⟨G,d,j,hi,hc,z,hz,hj,hp⟩

theorem corrections (setup : Setup) (x : α → E)
    (hW : V.extendsOn (Finset.univ.image (fun j => κ₀ (x j)))) :
    let _ := ρ.toAlgebra
    ∃ (M : Arithmetic V.π) (F : Family (V.i ≫ M.j) V.ι) (u : α → F.I),
      (∀ i, F.w (u i) = κ₀ (x i)) ∧
      ∀ b : BaseForm K x, Nonempty (V.Correction M F b.order (aeval x b.P)) := by
  intro _
  obtain ⟨A⟩ := RPH.ProjectiveLine.pencil
  have he : ∀ z ∈ Finset.univ.image (fun j => κ₀ (x j)), ∃ c : E, κ₀ c = z := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨x j,rfl⟩
  obtain ⟨M,F,hF,h⟩ := V.family_model setup A _ _ hW he
  have hw (i) := h _ (Finset.mem_image_of_mem (fun j => κ₀ (x j)) (Finset.mem_univ i))
  choose u hu using hw
  exact ⟨M,F,u,hu,V.correction M F setup hF x (fun i => ⟨u i,hu i⟩)⟩

theorem corrected_open [Algebra K E] [Algebra E Ω] [IsScalarTower E (RingOf E f.s l) Ω]
    (hρ : ρ = algebraMap K E) {x : α → E}
    (u : α → F.I) (hu : ∀ j : α, F.w (u j) = algebraMap E Ω (x j))
    (T : Finset (BaseForm K x)) (m : ℕ)
    (D : V.Correction M F (BaseForm.aggregate T m).order (aeval x (BaseForm.aggregate T m).P))
    (U : V.X.Opens) (φ : Γ(V.X,U) →+* Ω)
    (hφ : let _ := φ.toAlgebra
          IsFractionRing Γ(V.X,U) Ω)
    (B : V.Coefficients M F U φ) (A : V.Coefficients M D.G U φ)
    (g : K →+* Γ(V.X,U)) (hg : ∀ c, φ (g c) = algebraMap E Ω (algebraMap K E c))
    (w q δ : Γ(V.X,U))
    (hq : φ q = η * φ (w^m * (∏ b ∈ T, BaseForm.localValue g (B.coeff ∘ u)
      (fun _ => B.coeff F.k) b) ^ m * δ^m)) :
    ∃ q' : Γ(V.X,U), φ q' = η * φ (w^m * A.coeff D.j * δ^m) := by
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
  exact BaseForm.replacement g _ _ hg hv T m D.z (F.w B.j) η (by rw [B.one]; exact isUnit_one)
    (B.ratio B.j) hc he hq

end RPH.ModelHeight.Cover
