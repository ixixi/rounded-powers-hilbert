module

public import RPH.GenericImage

@[expose] public section


/-! Simultaneous stabilization of countably many relations. Only the
germ of each coefficient is needed, even for moving denominators. -/
noncomputable section
open Filter Module Height NumberField RPH.Parameters RPH.Moving
open scoped Classical Topology
namespace RPH.GenericGerms
variable {K E A : Type} [Field K] [Field E]

def emit (K : Type) [Field K] : (ℕ → K) →+* Sequences K where
  toFun f := ↑f
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem emit_eq {y z : ℕ → K} : emit K y = emit K z ↔ y =ᶠ[atTop] z := Germ.coe_eq

def linearEmit (K : Type) [Field K] : (ℕ → K) →ₗ[K] Sequences K where
  toFun := emit K
  map_add' := map_add _
  map_smul' _ _ := rfl

theorem lift_exists (K : Type) [Field K] :
    ∃ G : Sequences K →ₗ[K] (ℕ → K), ∀ x, emit K (G x) = x := by
  have hs : Function.Surjective (linearEmit K) := by
    intro x
    induction x using Germ.inductionOn with
    | h x => exact ⟨x,rfl⟩
  obtain ⟨G,hG⟩ := (linearEmit K).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  exact ⟨G,fun x => DFunLike.congr_fun hG x⟩

def restrict (K : Type) [Field K] {r : ℕ → ℕ} (hr : StrictMono r) :
    Sequences K →+* Sequences K where
  toFun x := x.compTendsto r hr.tendsto_atTop
  map_one' := rfl
  map_zero' := rfl
  map_add' x y := Germ.inductionOn₂ x y fun _ _ => rfl
  map_mul' x y := Germ.inductionOn₂ x y fun _ _ => rfl

theorem restrict_emit {r : ℕ → ℕ} (hr : StrictMono r) (x : ℕ → K) :
    restrict K hr (emit K x) = emit K (x ∘ r) := rfl

theorem unit_nonzero {x : ℕ → K} (h : IsUnit (emit K x)) :
    ∀ᶠ n in atTop, x n ≠ 0 := by
  obtain ⟨G,hG⟩ := lift_exists K
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp h
  have he : emit K (x * G y) = emit K 1 := by rw [map_mul,hG,hy,map_one]
  filter_upwards [emit_eq.mp he] with n hn
  exact left_ne_zero_of_mul (by rw [← Pi.mul_apply,hn]; exact one_ne_zero : x n * G y n ≠ 0)

theorem unit_of_nonzero {x : ℕ → K} (h : ∀ᶠ n in atTop, x n ≠ 0) :
    IsUnit (emit K x) := by
  refine isUnit_iff_exists_inv.mpr ⟨emit K (x⁻¹),?_⟩
  rw [← map_mul,← map_one (emit K),emit_eq]
  exact h.mono (fun n hn => mul_inv_cancel₀ hn)

theorem stabilize [Countable A] (x : A → Sequences K) :
    ∃ r : ℕ → ℕ, ∃ hr : StrictMono r,
      ∀ i, restrict K hr (x i) = 0 ∨ IsUnit (restrict K hr (x i)) := by
  obtain ⟨G,hG⟩ := lift_exists K
  let b (n : ℕ) (i : A) := decide (G (x i) n = 0)
  obtain ⟨v,r,hr,hv⟩ := CompactSpace.tendsto_subseq b
  refine ⟨r,hr,fun i => ?_⟩
  have he : ∀ᶠ n in atTop, b (r n) i = v i :=
    (tendsto_pi_nhds.mp hv i).eventually (show ∀ᶠ w in 𝓝 (v i), w = v i by simp [nhds_discrete])
  rw [← hG (x i),restrict_emit]
  cases h : v i with
  | false =>
    right
    apply unit_of_nonzero
    simpa [b,h] using he
  | true =>
    left
    rw [← map_zero (emit K),emit_eq]
    filter_upwards [he] with n hn
    simpa [b,h] using hn

def combination {E K A : Type} [Field E] [Field K] (φ : E →+* Sequences K)
    (z : A → Sequences K) (a : A →₀ E) : Sequences K :=
  ∑ i ∈ a.support, φ (a i) * z i

theorem restricted_sum (φ : E →+* Sequences K) (z : A → Sequences K) (a : A →₀ E)
    {r : ℕ → ℕ} (hr : StrictMono r) :
    restrict K hr (combination φ z a) =
      combination ((restrict K hr).comp φ) (restrict K hr ∘ z) a := by
  simp [combination]

theorem span_units (φ : E →+* Sequences K) (z : A → Sequences K)
    (h : ∀ a : A →₀ E, combination φ z a = 0 ∨ IsUnit (combination φ z a)) :
    let _ := φ.toAlgebra
    ∀ x ∈ Submodule.span E (Set.range z), x ≠ 0 → IsUnit x := by
  intro _ x hx hn
  obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  have he : combination φ z a = x := by
    simp only [Finsupp.sum,Algebra.smul_def] at ha
    exact ha
  rw [← he] at hn ⊢
  exact (h a).resolve_left hn

theorem tower [Algebra K E] (φ : E →+* Sequences K)
    (h : ∀ a : K, φ (algebraMap K E a) = emit K (fun _ => a)) :
    let _ := φ.toAlgebra
    IsScalarTower K E (Sequences K) := by
  intro _
  constructor
  intro a b x
  rw [Algebra.smul_def a b,Algebra.smul_def,Algebra.smul_def b,map_mul,mul_assoc]
  change φ (algebraMap K E a) * _ = _
  rw [h]
  suffices ∀ y : Sequences K, emit K (fun _ => a) * y = a • y from this _
  intro y
  induction y using Germ.inductionOn with
  | h => rfl

theorem restrict_regular [Countable E] [Countable A]
    (φ : E →+* Sequences K) (z : A → Sequences K) :
    ∃ r : ℕ → ℕ, ∃ hr : StrictMono r,
      let _ := ((restrict K hr).comp φ).toAlgebra
      ∀ x ∈ Submodule.span E (Set.range (restrict K hr ∘ z)), x ≠ 0 → IsUnit x := by
  obtain ⟨r,hr,h⟩ := stabilize (combination φ z)
  refine ⟨r,hr,span_units _ _ ?_⟩
  intro a
  rw [← restricted_sum]
  exact h a

theorem stable_moving [NumberField K] [Algebra K E]
    (st : FixedST K) (φ : E →+* Sequences K)
    (h : ∀ a : K, φ (algebraMap K E a) = emit K (fun _ => a))
    (G : Sequences K →ₗ[K] (ℕ → K)) (hG : ∀ x, emit K (G x) = x)
    (S : Finset (FinitePlace K)) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hsmall : ∀ a, Sublinear m (fun n => logHeight₁ (G (φ a) n))) :
    let _ := φ.toAlgebra
    ∀ U : Submodule E (Sequences K), (∀ w ∈ U, w ≠ 0 → IsUnit w) →
      ∀ (J : Type) [Fintype J] [Nonempty J] (b : Basis J E U),
      Sublinear m (fun n => outsidePlus S (fun j => G (b j).val n)) →
      ∀ C : ℝ, 0 < C →
      (∀ᶠ n in atTop, ∀ i, logHeight₁ (G (b i).val n) / (m n:ℝ) ≤ C) →
      MovingLower E (fun (w : Moving.Place S) (u : U) n => localLog w (G u.val n) / (m n:ℝ)) J := by
  intro _ U hn J _ _ b hout C hC hh
  let := tower φ h
  let ev (n : ℕ) : Dual K U := (LinearMap.proj n).comp
    (G.comp (U.subtype.restrictScalars K))
  have hev (w : U) (hw : w ≠ 0) : ∀ᶠ n in atTop, ev n w ≠ 0 := by
    apply unit_nonzero (x := G w.val)
    rw [hG]
    exact hn w.val w.property (fun h' => hw (Subtype.ext h'))
  have hmul (a : E) (w : U) : ∀ᶠ n in atTop, ev n (a • w) = G (φ a) n * ev n w := by
    have he : emit K (G (a • w.val)) = emit K (G (φ a) * G w.val) := by
      rw [map_mul,hG,hG,hG,Algebra.smul_def];rfl
    exact emit_eq.mp he
  exact moving_bases st S hm b ev (fun a => G (φ a)) hev hmul hsmall hout hC hh

end RPH.GenericGerms
