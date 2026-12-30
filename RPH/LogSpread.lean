module

public import RPH.LogLocal

@[expose] public section


/-! On a scheme of finite type, a rational derivation preserving a
given local ring preserves the local rings on a neighborhood. -/
noncomputable section
open Filter Topology NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.Projection RPH.ModelHeight RPH.Laurent
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {K Ω C : Type} [Field K] [Field Ω] [CommRing C] [Algebra K Ω]

theorem derivation_algebra [Algebra K C] (g : C →+* Ω) (O : Subring Ω)
    (h : ∀ c, g c ∈ O) (hg : ∀ c, g (algebraMap K C c) = algebraMap K Ω c)
    (δ : Derivation K Ω Ω) (s : Finset C) (hs : Algebra.adjoin K (↑s : Set C) = ⊤)
    (hδ : ∀ c ∈ s, δ (g c) ∈ O) (c : C) : δ (g c) ∈ O := by
  have hc : c ∈ Algebra.adjoin K (↑s : Set C) := by rw [hs]; trivial
  induction hc using Algebra.adjoin_induction with
  | mem c hc => exact hδ _ hc
  | algebraMap r => rw [hg,Derivation.map_algebraMap]; exact O.zero_mem
  | add x y _ _ hx hy => rw [map_add,map_add]; exact O.add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact O.add_mem (O.mul_mem (h x) hy) (O.mul_mem (h y) hx)

theorem derivation_stalk {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (σ : X.functionField ≃+* Ω) {U : X.Opens} [Nonempty U] (ha : IsAffineOpen U)
    (y : U) (δ : Derivation K Ω Ω)
    (hδ : ∀ c : Γ(X,U), δ (inField σ U c) ∈ (fromStalk σ y.val).range) :
    ∀ t ∈ (fromStalk σ y.val).range, δ t ∈ (fromStalk σ y.val).range := by
  rintro _ ⟨t,rfl⟩
  let _ := X.presheaf.algebra_section_stalk y
  have := ha.isLocalization_stalk y
  obtain ⟨⟨u,v⟩,he⟩ := IsLocalization.surj (ha.primeIdealOf y).asIdeal.primeCompl t
  obtain ⟨w,hw⟩ := IsLocalization.map_units (O y.val) v
  change (w : O y.val) = X.presheaf.germ U y.val y.property v.val at hw
  change t * X.presheaf.germ U y.val y.property v.val = X.presheaf.germ U y.val y.property u at he
  let g := fromStalk σ y.val
  have hm : g t * g w = inField σ U u := by
    rw [← map_mul,hw,he]
    exact fromStalk_germ σ y.property _
  have hinv : g w * g (↑w⁻¹) = 1 := by rw [← map_mul,Units.mul_inv,map_one]
  have hv : δ (g w) ∈ g.range := by
    rw [hw,show g _ = inField σ U v.val from fromStalk_germ σ y.property _]
    exact hδ _
  have hh : δ (g t) * g w = δ (inField σ U u) - g t * δ (g w) := by
    rw [← hm,Derivation.leibniz,smul_eq_mul,smul_eq_mul,add_sub_cancel_left,mul_comm]
  have hh' : δ (g t) = (δ (inField σ U u) - g t * δ (g w)) * g (↑w⁻¹) := by
    rw [← hh,mul_assoc,hinv,mul_one]
  rw [hh']
  exact g.range.mul_mem (g.range.sub_mem (hδ _) (g.range.mul_mem ⟨_,rfl⟩ hv)) ⟨_,rfl⟩

omit [Algebra K Ω] in
theorem nearby {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (σ : X.functionField ≃+* Ω) {y : X} {u : Ω} (h : u ∈ (fromStalk σ y).range) :
    ∀ᶠ z in 𝓝 y, u ∈ (fromStalk σ z).range := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨U,hy,r,hr⟩ := X.presheaf.exists_germ_eq a
  have : Nonempty U := ⟨⟨y,hy⟩⟩
  filter_upwards [U.isOpen.mem_nhds hy] with z hz
  refine ⟨X.presheaf.germ U z hz r,?_⟩
  rw [fromStalk_germ σ hz,← fromStalk_germ σ hy,hr,ha]

end RPH.LogForm
