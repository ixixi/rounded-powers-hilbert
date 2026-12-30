module

public import RPH.Center
public import RPH.Torus
public import Mathlib.Tactic.LinearCombination

@[expose] public section


/-! Equivariant local Laurent approximants to a real sequence.
A finite family of coefficients at the distinguished embedding determines
the archimedean charts by transport. Finite charts are zero. -/
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
namespace RPH
variable {k d : ℕ} {K : Type} [Field K] [NumberField K]

structure LocalFrame (a : ℕ → Fin k → ℝ) (K : Type) [Field K] [NumberField K] where
  [galois : IsGalois ℚ K]
  incl : K →ₐ[ℚ] ℂ
  M : ℕ
  pos : 0 < M
  s : ℕ
  g : Multiplicative (Fin s → ℤ) →* Kˣ
  free : Function.Injective g
  support : Finset (Fin s → ℤ)
  seed : ℕ → K → Fin k → K
  covers : ∀ c x, seed c x ≠ 0 → ∀ σ : K ≃ₐ[ℚ] K, ∃ u ∈ support,
    (g (Multiplicative.ofAdd u) : K) = σ x
  lift : ∀ c n i, incl (∑ u ∈ support, (g (Multiplicative.ofAdd u) : K)^n *
    seed c (g (Multiplicative.ofAdd u)) i) = (a (M*n+c) i : ℂ)

namespace LocalFrame
variable {a : ℕ → Fin k → ℝ} (f : LocalFrame a K)

def value (u : Fin f.s → ℤ) : K := f.g (Multiplicative.ofAdd u)

theorem value_injective : Function.Injective f.value := by
  intro u v h
  exact Multiplicative.ofAdd.injective (f.free (Units.ext h))

def coeff (c : ℕ) (v : Place K) (x : K) : Fin k → K :=
  match v with
  | .inl σ => σ.symm ∘ f.seed c (σ x)
  | .inr _ => 0

def center (m : ℕ) (i : Fin k) : K :=
  ∑ u ∈ f.support, f.value u ^ (0:ℕ) * f.seed m (f.value u) i

theorem lift_center (m : ℕ) (i : Fin k) : f.incl (f.center m i) = a m i := by
  simpa only [center,value,Nat.mul_zero,zero_add] using f.lift m 0 i

theorem support_of_chart {c : ℕ} {v : Place K} {x : K}
    (h : f.coeff c v x ≠ 0) : ∃ u ∈ f.support, f.value u = x := by
  cases v with
  | inr => exact (h rfl).elim
  | inl σ =>
    have hn : f.seed c (σ x) ≠ 0 := by
      intro he
      exact h (by funext i; simp [coeff,he])
    simpa only [value,AlgEquiv.symm_apply_apply] using f.covers c (σ x) hn σ.symm

theorem conjugate_chart (c : ℕ) (σ : K ≃ₐ[ℚ] K) {x : K} {v : Place K}
    (hv : grows f.incl v x) :
    ∃ w : Place K, grows f.incl w (σ x) ∧ f.coeff c w (σ x) = σ ∘ f.coeff c v x := by
  cases v with
  | inl τ =>
    refine ⟨.inl (σ.symm.trans τ),?_,?_⟩
    · simpa [grows] using hv
    · funext i; simp [coeff]
  | inr v =>
    have hn : ¬ IsIntegral ℤ (σ x) := by
      intro h
      have hx : IsIntegral ℤ x := by simpa using h.map σ.symm
      exact (not_lt_of_ge (v.valuation_le_one (K := K) (⟨x,hx⟩ : 𝓞 K))) hv
    obtain ⟨p,hp⟩ := growing_finite hn
    exact ⟨.inr p,hp,by funext i; simp [coeff]⟩

def W (c : ℕ) : Submodule K (Fin k → K) :=
  Submodule.span K {y | ∃ (x : K) (v w : Place K), grows f.incl v x ∧ grows f.incl w x ∧
    y = f.coeff c v x - f.coeff c w x}

theorem stable (c : ℕ) (σ : K ≃ₐ[ℚ] K) {x : Fin k → K} (hx : x ∈ f.W c) :
    σ ∘ x ∈ f.W c := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b,v,w,hv,hw,rfl⟩ := hy
    obtain ⟨v',hv',ev⟩ := f.conjugate_chart c σ hv
    obtain ⟨w',hw',ew⟩ := f.conjugate_chart c σ hw
    apply Submodule.subset_span
    exact ⟨_,_,_,hv',hw',by rw [ev,ew]; funext i; simp⟩
  | zero => rw [show σ ∘ (0 : Fin k → K) = 0 by funext i; simp]; exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    convert Submodule.add_mem _ ha hb using 1
    funext i; simp
  | smul t a _ ha =>
    convert Submodule.smul_mem _ (σ t) ha using 1
    funext i; simp

theorem projected_unique (π : (Fin k → K) →ₗ[K] (Fin d → K)) {c : ℕ}
    (hker : LinearMap.ker π = f.W c) {x : K} {v w : Place K}
    (hv : grows f.incl v x) (hw : grows f.incl w x) :
    π (f.coeff c v x) = π (f.coeff c w x) := by
  rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,hker]
  exact Submodule.subset_span ⟨x,v,w,hv,hw,rfl⟩

theorem projected_integral (π : (Fin k → K) →ₗ[K] (Fin d → K)) {c : ℕ}
    (hker : LinearMap.ker π = f.W c) {x : K} {v : Place K}
    (hv : grows f.incl v x) (hn : π (f.coeff c v x) ≠ 0) : IsIntegral ℤ x := by
  by_contra h
  obtain ⟨p,hp⟩ := growing_finite h
  exact hn ((f.projected_unique π hker hv (w := .inr p) hp).trans (map_zero π))

def projected (π : (Fin k → K) →ₗ[K] (Fin d → K)) (c : ℕ)
    (u : Fin f.s → ℤ) : Fin d → K :=
  if h : ∃ v, grows f.incl v (f.value u) then
    π (f.coeff c h.choose (f.value u)) else 0

theorem projected_eq (π : (Fin k → K) →ₗ[K] (Fin d → K)) (c : ℕ)
    (hker : LinearMap.ker π = f.W c) (u : Fin f.s → ℤ) {v : Place K}
    (hv : grows f.incl v (f.value u)) :
    f.projected π c u = π (f.coeff c v (f.value u)) := by
  have h : ∃ w, grows f.incl w (f.value u) := ⟨_,hv⟩
  rw [projected,dite_eq_left h]
  exact f.projected_unique π hker h.choose_spec hv

def pullback (π : (Fin k → K) →ₗ[K] (Fin d → K)) (c N : ℕ) (i : Fin d) :
    Functions f.s ℂ :=
  ∑ u ∈ f.support,
    algebraMap ℂ (Functions f.s ℂ) (f.incl (f.projected π c u i)) *
      ∏ j, (algebraMap (Params f.s ℂ) (Functions f.s ℂ) (MvPolynomial.X j) ^ N) ^ u j

abbrev RationalProjection (π : (Fin k → K) →ₗ[K] (Fin d → K)) : Prop :=
  Frame.RationalProjection π

def GoodAt (c : ℕ) : Prop :=
  ∀ (d : ℕ) (π : (Fin k → K) →ₗ[K] (Fin d → K)), Function.Surjective π →
    RationalProjection π → LinearMap.ker π = f.W c → Geometric (f.pullback π c)

def Good : Prop := ∀ c < f.M, f.GoodAt c

theorem chart_sum (σ : K ≃ₐ[ℚ] K) (c n : ℕ) :
    ∑ u ∈ f.support, (f.value u)^n • f.coeff c (.inl σ) (f.value u) =
      fun j => σ.symm (f.center (f.M*n+c) j) := by
  funext i
  apply σ.injective
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,coeff,Function.comp_apply,
    map_sum,map_mul,map_pow,AlgEquiv.apply_symm_apply]
  let T := f.support.image f.value
  let B := f.support.image (σ ∘ f.value)
  let p (x : K) := x^n * f.seed c x i
  have h (τ : K ≃ₐ[ℚ] K) (x : K) (hn : f.seed c x ≠ 0) :
      x ∈ f.support.image (τ ∘ f.value) := by
    obtain ⟨u,hu,he⟩ := f.covers _ _ hn τ.symm
    change f.value u = _ at he
    exact Finset.mem_image.mpr ⟨u,hu,by simp [he]⟩
  have hs (U : Finset K) (hu : U ⊆ B ∪ T)
      (hc : ∀ x, f.seed c x ≠ 0 → x ∈ U) :
      ∑ x ∈ U, p x = ∑ x ∈ B ∪ T, p x := by
    apply Finset.sum_subset hu
    intro x _ hx
    have he : f.seed c x = 0 := not_ne_iff.mp (fun hn => hx (hc x hn))
    simp [p,he]
  have e : ∑ x ∈ B, p x = ∑ x ∈ T, p x :=
    (hs B Finset.subset_union_left (h σ)).trans
      (hs T Finset.subset_union_right (h (AlgEquiv.refl))).symm
  unfold B T at e
  rw [Finset.sum_image (σ.injective.comp f.value_injective).injOn,
    Finset.sum_image f.value_injective.injOn] at e
  exact e.trans (f.incl.injective ((f.lift c n i).trans (f.lift_center _ _).symm))

/- An elementary elimination of the distinct bases in a finite power sum. -/
omit [NumberField K] in
theorem power_unique {I : Type} {v : I → K} (hv : Function.Injective v)
    (S : Finset I) (b : I → K) (h : ∀ n : ℕ, ∑ i ∈ S, v i ^ n * b i = 0) :
    ∀ i ∈ S, b i = 0 := by
  induction S using Finset.induction_on generalizing b with
  | empty => simp
  | @insert i S hi ih =>
    have hh (n : ℕ) : v i ^ n * b i + ∑ j ∈ S, v j ^ n * b j = 0 := by
      simpa only [Finset.sum_insert hi] using h n
    have e (n : ℕ) : ∑ j ∈ S, v j ^ n * ((v j - v i) * b j) = 0 := by
      have he : ∑ j ∈ S, v j ^ n * ((v j - v i) * b j) =
          (∑ j ∈ S, v j ^ (n+1) * b j) - v i * ∑ j ∈ S, v j ^ n * b j := by
        rw [Finset.mul_sum,← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [he]
      linear_combination hh (n+1) - v i * hh n
    have hz (j) (hj : j ∈ S) : b j = 0 :=
      (mul_eq_zero.mp (ih _ e j hj)).resolve_left (sub_ne_zero.mpr
        (fun h => hi (hv h ▸ hj)))
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|h'
    · have he : ∑ t ∈ S, v t ^ (0:ℕ) * b t = 0 :=
        Finset.sum_eq_zero (fun t ht => by rw [hz t ht,mul_zero])
      have ht := hh 0
      rw [he,add_zero,pow_zero,one_mul] at ht
      exact ht
    exact hz j h'

/-- Conjugate representatives give the same Laurent coefficients since
the centres are real and the bases are distinct. -/
theorem same (σ τ : K ≃ₐ[ℚ] K) (h : ∀ x, ‖f.incl (σ x)‖ = ‖f.incl (τ x)‖)
    (c : ℕ) (x : K) : f.coeff c (.inl σ) x = f.coeff c (.inl τ) x := by
  let φ := f.incl.toRingHom.comp σ.toRingEquiv.toRingHom
  let ψ := f.incl.toRingHom.comp τ.toRingEquiv.toRingHom
  have hh : InfinitePlace.mk φ = InfinitePlace.mk ψ :=
    Subtype.ext (DFunLike.ext _ _ h)
  funext i
  have he (m : ℕ) : σ.symm (f.center m i) = τ.symm (f.center m i) := by
    have hs : φ (σ.symm (f.center m i)) = a m i := by
      change f.incl (σ (σ.symm _)) = _
      rw [σ.apply_symm_apply,f.lift_center]
    apply ψ.injective
    have ht : ψ (τ.symm (f.center m i)) = a m i := by
      change f.incl (τ (τ.symm _)) = _
      rw [τ.apply_symm_apply,f.lift_center]
    rw [ht]
    rcases InfinitePlace.mk_eq_iff.mp hh with e|e
    · exact e ▸ hs
    · rw [← e]
      change star (φ _) = _
      simp [hs]
  let b (u : Fin f.s → ℤ) := f.coeff c (.inl σ) (f.value u) i - f.coeff c (.inl τ) (f.value u) i
  have hz (n : ℕ) : ∑ u ∈ f.support, f.value u ^ n * b u = 0 := by
    have hd := (congrFun (f.chart_sum σ c n) i).trans
      ((he _).trans (congrFun (f.chart_sum τ c n) i).symm)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hd
    simp only [b,mul_sub,Finset.sum_sub_distrib,hd,sub_self]
  by_cases h' : ∃ u ∈ f.support, f.value u = x
  · obtain ⟨u,hu,rfl⟩ := h'
    exact sub_eq_zero.mp (power_unique f.value_injective f.support b hz _ hu)
  have h₀ (v : Place K) : f.coeff c v x = 0 :=
    not_ne_iff.mp (fun h => h' (f.support_of_chart h))
  rw [h₀,h₀]

end LocalFrame
end RPH
