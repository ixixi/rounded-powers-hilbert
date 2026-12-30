module

public import RPH.Limits
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section


/-! The local difference space, the function-field criterion, and the case in
which every direction is free. We use multiplicative valuations at finite
places because only the comparison with one is needed there. -/
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
namespace RPH
variable {k s d : ℕ} {K : Type} [Field K] [NumberField K]

theorem growing_finite {x : K} (hn : ¬ IsIntegral ℤ x) :
    ∃ v : HeightOneSpectrum (𝓞 K), 1 < v.valuation K x := by
  by_contra! h
  obtain ⟨a,ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x h
  exact hn (ha ▸ (show IsIntegral ℤ (algebraMap (𝓞 K) K a) from a.property))

/-- A chart is indexed by an archimedean embedding relative to the chosen
embedding, or by a prime ideal. Complex conjugate charts may be repeated. -/
abbrev Place (K : Type) [Field K] [NumberField K] :=
  (K ≃ₐ[ℚ] K) ⊕ HeightOneSpectrum (𝓞 K)

def grows (ι : K →ₐ[ℚ] ℂ) (v : Place K) (x : K) : Prop :=
  match v with
  | .inl σ => 1 < ‖ι (σ x)‖
  | .inr p => 1 < p.valuation K x

def chart (b : Fin k → K) (M c : ℕ) (v : Place K) (x : K) : Fin k → K :=
  match v with
  | .inl σ => fun i => if σ x = b i ^ M then σ.symm (b i ^ c) else 0
  | .inr _ => 0

/-- Index the monomials by their values in the free multiplicative group. -/
def differences (ι : K →ₐ[ℚ] ℂ) (b : Fin k → K) (M c : ℕ) : Submodule K (Fin k → K) :=
  Submodule.span K {y | ∃ (x : K) (v w : Place K), grows ι v x ∧ grows ι w x ∧
    y = chart b M c v x - chart b M c w x}

theorem projected_unique {ι : K →ₐ[ℚ] ℂ} {b : Fin k → K} {M c : ℕ}
    (π : (Fin k → K) →ₗ[K] (Fin d → K))
    (hker : LinearMap.ker π = differences ι b M c)
    {x : K} {v w : Place K} (hv : grows ι v x) (hw : grows ι w x) :
    π (chart b M c v x) = π (chart b M c w x) := by
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, hker]
  exact Submodule.subset_span ⟨x,v,w,hv,hw,rfl⟩

theorem projected_integral {ι : K →ₐ[ℚ] ℂ} {b : Fin k → K} {M c : ℕ}
    (π : (Fin k → K) →ₗ[K] (Fin d → K))
    (hker : LinearMap.ker π = differences ι b M c)
    {x : K} {v : Place K} (hv : grows ι v x)
    (hn : π (chart b M c v x) ≠ 0) : IsIntegral ℤ x := by
  by_contra h
  obtain ⟨p,hp⟩ := growing_finite h
  exact hn ((projected_unique π hker hv (w := .inr p) hp).trans (map_zero π))

theorem differences_full (ι : K →ₐ[ℚ] ℂ) (b : Fin k → K) (a : Fin k → ℝ)
    (hemb : ∀ i, ι (b i) = a i) (ha : ∀ i, 1 < a i) (hinj : Function.Injective a)
    (hni : ∀ i, ¬ IsIntegral ℤ (a i)) {M : ℕ} (hm : 0 < M) (c : ℕ) :
    differences ι b M c = ⊤ := by
  have hbi (i) : b i ≠ 0 := by
    intro h
    have h0 : (a i : ℂ) = 0 := by rw [← hemb, h, map_zero]
    have h0' : a i = 0 := by exact_mod_cast h0
    linarith [ha i]
  have hp : Function.Injective (fun i => b i ^ M) := by
    intro i j hij
    have hpow := congrArg ι hij
    simp only [map_pow, hemb] at hpow
    apply hinj
    exact (pow_left_inj₀ (by linarith [ha i] : 0 ≤ a i) (by linarith [ha j] : 0 ≤ a j)
      hm.ne').mp (by exact_mod_cast hpow)
  apply top_unique
  rw [← (Pi.basisFun K (Fin k)).span_eq, Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  have hnot : ¬IsIntegral ℤ (b i ^ M) := by
    intro h
    have h' := (IsIntegral.of_pow hm h).map ι
    rw [hemb] at h'
    exact hni i ((isIntegral_algebraMap_iff (A := ℝ)).mp h')
  obtain ⟨p,hp'⟩ := growing_finite hnot
  have hg : grows ι (.inl (AlgEquiv.refl)) (b i ^ M) := by
    change 1 < ‖ι (b i ^ M)‖
    rw [map_pow, hemb, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith [ha i])]
    exact one_lt_pow₀ (ha i) hm.ne'
  rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ (pow_ne_zero c (hbi i))]
  apply Submodule.subset_span
  refine ⟨b i ^ M, .inl (AlgEquiv.refl), .inr p, hg, hp', ?_⟩
  funext j
  by_cases h : i = j
  · subst j; simp [chart, Pi.basisFun_apply]
  · have hpow : b i ^ M ≠ b j ^ M := fun he => h (hp he)
    simp [chart, Pi.basisFun_apply, hpow, Ne.symm h]

/-- Relative algebraic closedness and dominance, in the characteristic-zero
function-field formulation over the algebraically closed constants. -/
def RegularMap (Y : Fin d → Functions s ℂ) : Prop :=
  AlgebraicIndependent ℂ Y ∧
    let T := IntermediateField.adjoin ℂ (Set.range Y)
    ∀ x : Functions s ℂ, IsAlgebraic T x → x ∈ T

theorem regularMap_empty [IsEmpty (Fin d)] (Y : Fin d → Functions s ℂ) : RegularMap Y := by
  refine ⟨algebraicIndependent_empty_type, ?_⟩
  dsimp
  rw [Set.range_eq_empty, IntermediateField.adjoin_empty]
  intro x hx
  have h : x ∈ algebraicClosure ℂ (Functions s ℂ) :=
    mem_algebraicClosure_iff.mpr (hx.restrictScalars ℂ)
  rwa [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure ℂ (Functions s ℂ))] at h

/-- All positive common powers, never just the first pullback. -/
def Geometric (Y : ℕ → Fin d → Functions s ℂ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → RegularMap (Y N)

theorem geometric_of_full {ι : K →ₐ[ℚ] ℂ} {b : Fin k → K} {M c : ℕ}
    (π : (Fin k → K) →ₗ[K] (Fin d → K)) (hsurj : Function.Surjective π)
    (hker : LinearMap.ker π = differences ι b M c)
    (hfull : differences ι b M c = ⊤) (Y : ℕ → Fin d → Functions s ℂ) : Geometric Y := by
  have hzero : π = 0 := LinearMap.ker_eq_top.mp (hker.trans hfull)
  have hempty : IsEmpty (Fin d) := by
    constructor
    intro i
    obtain ⟨x,hx⟩ := hsurj (fun _ => 1)
    rw [hzero] at hx
    exact zero_ne_one (congrFun hx i : (0 : K) = 1)
  exact fun N _ => regularMap_empty (Y N)


/-- Data chosen before the residue class. The equality of subgroups records
that the characters are a basis of precisely the group of conjugate powers. -/
structure Frame (a : Fin k → ℝ) (K : Type) [Field K] [NumberField K] where
  [galois : IsGalois ℚ K]
  incl : K →ₐ[ℚ] ℂ
  b : Fin k → K
  lift : ∀ i, incl (b i) = a i
  M : ℕ
  pos : 0 < M
  s : ℕ
  g : Multiplicative (Fin s → ℤ) →* Kˣ
  free : Function.Injective g
  generated : g.range = Subgroup.closure
    {x : Kˣ | ∃ (σ : K ≃ₐ[ℚ] K) (i : Fin k), (x : K) = σ (b i ^ M)}
  support : Finset (Fin s → ℤ)
  covers : ∀ (σ : K ≃ₐ[ℚ] K) (i : Fin k), ∃ u ∈ support,
      (g (Multiplicative.ofAdd u) : K) = σ (b i ^ M)

namespace Frame
variable {a : Fin k → ℝ} (f : Frame a K)

def value (u : Fin f.s → ℤ) : K := f.g (Multiplicative.ofAdd u)

def W (c : ℕ) := differences f.incl f.b f.M c

def projected (π : (Fin k → K) →ₗ[K] (Fin d → K)) (c : ℕ)
    (u : Fin f.s → ℤ) : Fin d → K :=
  if h : ∃ v, grows f.incl v (f.value u) then
    π (chart f.b f.M c h.choose (f.value u)) else 0

theorem projected_eq (π : (Fin k → K) →ₗ[K] (Fin d → K)) (c : ℕ)
    (hker : LinearMap.ker π = f.W c) (u : Fin f.s → ℤ) {v : Place K}
    (hv : grows f.incl v (f.value u)) :
    f.projected π c u = π (chart f.b f.M c v (f.value u)) := by
  have h : ∃ w, grows f.incl w (f.value u) := ⟨_,hv⟩
  rw [projected, dite_eq_left h]
  exact projected_unique π hker h.choose_spec hv

/-- The Laurent tuple at the generic torus point after the Nth power map. -/
def pullback (π : (Fin k → K) →ₗ[K] (Fin d → K)) (c N : ℕ) (i : Fin d) :
    Functions f.s ℂ :=
  ∑ u ∈ f.support,
    algebraMap ℂ (Functions f.s ℂ) (f.incl (f.projected π c u i)) *
      ∏ j, (algebraMap (Params f.s ℂ) (Functions f.s ℂ) (MvPolynomial.X j) ^ N) ^ u j

def RationalProjection (π : (Fin k → K) →ₗ[K] (Fin d → K)) : Prop :=
  ∀ i j, ∃ r : ℚ, π (Pi.single i 1) j = algebraMap ℚ K r

def GoodAt (c : ℕ) : Prop :=
  ∀ (d : ℕ) (π : (Fin k → K) →ₗ[K] (Fin d → K)), Function.Surjective π →
    RationalProjection π → LinearMap.ker π = f.W c → Geometric (f.pullback π c)

def Good : Prop := ∀ c < f.M, f.GoodAt c

theorem good_nonintegral (ha : ∀ i, 1 < a i) (hinj : Function.Injective a)
    (hni : ∀ i, ¬ IsIntegral ℤ (a i)) : f.Good := by
  intro c _ d π hπ _ hk
  exact geometric_of_full π hπ hk
    (differences_full f.incl f.b a f.lift ha hinj hni f.pos c) _

theorem good_rational (q : ℚ) (hq : 1 < q) (hden : q.den ≠ 1)
    (D : Fin k → ℕ) (hD : ∀ i, 0 < D i) (hinj : Function.Injective D)
    (g : Frame (fun i => (q : ℝ) ^ D i) K) : g.Good := by
  have hqr : (1 : ℝ) < q := by exact_mod_cast hq
  apply g.good_nonintegral
  · exact fun i => one_lt_pow₀ hqr (hD i).ne'
  · exact (pow_right_strictMono₀ hqr).injective.comp hinj
  · intro i hi
    have hv : IsIntegral ℤ q := isIntegral_ratCast_iff.mp (IsIntegral.of_pow (hD i) hi)
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hv
    exact hden (by rw [← hy]; exact Rat.den_intCast y)

theorem good_three_halves (g : Frame (consecutive (3/2) 5) K) : g.Good := by
  have h : consecutive (3/2) 5 = (fun i : Fin 5 => ((3/2 : ℚ) : ℝ) ^ (i.val+1)) := by
    funext i; simp [consecutive]
  have fgood : ∀ g : Frame (consecutive (3/2) 5) K, g.Good := by
    rw [h]
    exact good_rational (K := K) (3/2) (by norm_num) (by norm_num)
      (fun i : Fin 5 => i.val+1) (fun i => Nat.succ_pos _)
      (fun i j he => Fin.ext (Nat.succ.inj he))
  exact fgood g

end Frame
end RPH
