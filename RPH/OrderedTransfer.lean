module

public import RPH.OrderedLines

@[expose] public section


/-! Transfer from complex paths to equality of the two embeddings on
every Laurent function algebraic over the fixed prefix. -/
noncomputable section
open Polynomial Finset
open scoped Classical unitInterval
namespace RPH.Ordered
open FreeClosure
variable {s n d N : ℕ} {K J : Type} [Field K] [Algebra ℂ K] [Fintype J]

theorem transfer (e : K ≃+* ℂ) (v : J → A s) (p : A s) (hp : Over (topE d v) p)
    (f g : A s →ₐ[ℂ] K) (hi : AlgebraicIndependent ℂ (f ∘ topE d v))
    (hd : d ≤ n) (F : I → A s →ₐ[ℂ] K) (hf : F 0 = f) (hg : F 1 = g)
    (hc : ∀ i : Fin s, Continuous fun u => e (F u (Y i)))
    (a : Fin n → ℂ) (he : ∀ u, e ∘ topE n (F u ∘ v) = a) :
    f p = g p := by
  rw [← hf,← hg]
  refine constant e F _ (by rwa [hf]) ?_ p hp (laurent_continuous e F hc p)
  intro u
  rw [topE_map,topE_map]
  funext i
  exact e.injective (congrFun ((he u).trans (he 0).symm) (Fin.castLE hd i))

def scale (e : K ≃+* ℂ) (l : ℂˣ) (x : Kˣ) : ℂ := l.val * e x.val

def unscale (e : K ≃+* ℂ) (l : ℂˣ) (z : ℂ) (h : z ≠ 0) : Kˣ :=
  Units.mk0 (e.symm (z / l.val)) ((map_ne_zero_iff _ e.symm.injective).mpr (div_ne_zero h l.ne_zero))

omit [Algebra ℂ K] in
theorem scale_ne (e : K ≃+* ℂ) (l : ℂˣ) (x : Kˣ) : scale e l x ≠ 0 :=
  mul_ne_zero l.ne_zero ((map_ne_zero_iff _ e.injective).mpr x.ne_zero)

omit [Algebra ℂ K] in
theorem unscale_scale (e : K ≃+* ℂ) (l : ℂˣ) (x : Kˣ) (h : scale e l x ≠ 0) :
    unscale e l (scale e l x) h = x := by
  apply Units.ext
  simp [scale,unscale,l.ne_zero]

omit [Algebra ℂ K] in
theorem scale_unscale (e : K ≃+* ℂ) (l : ℂˣ) (z : ℂ) (h : z ≠ 0) :
    scale e l (unscale e l z h) = z := by
  simp [scale,unscale]
  rw [mul_comm, div_mul_cancel₀ _ l.ne_zero]

omit [Algebra ℂ K] in
theorem scale_power (e : K ≃+* ℂ) (l : ℂˣ) (hl : l^N = -1) (x : Kˣ) :
    scale e l x ^ N = -e ↑(x ^ N) := by
  rw [scale,mul_pow,← Units.val_pow_eq_pow_val l,hl,Units.val_neg,Units.val_one,
    neg_one_mul,Units.val_pow_eq_pow_val,map_pow]

omit [Algebra ℂ K] in
theorem scale_side (e : K ≃+* ℂ) (l : ℂˣ) (hl : l^N = -1) (x : Kˣ) :
    scale e l x ^ N + (scale e l x ^ N)⁻¹ = -e (side N x) := by
  rw [scale_power e l hl]
  simp [side,Units.val_inv_eq_inv_val,add_comm]


def follow (e : K ≃+* ℂ) (l : ℂˣ) (y : I → J → ℂ) (hy : ∀ u i, y u i ≠ 0)
    (j : Fin s → J) (u : I) : A s →ₐ[ℂ] K :=
  atUnits (fun i => unscale e l (y u (j i)) (hy u (j i)))

omit [Fintype J] in
theorem endpoint (e : K ≃+* ℂ) (l : ℂˣ) (y : I → J → ℂ) (hy : ∀ u i, y u i ≠ 0)
    (j : Fin s → J) (u : I) (f : A s →ₐ[ℂ] K) (T : J → (A s)ˣ)
    (hj : ∀ i, T (j i) = Y i) (hf : y u = scale e l ∘ push f ∘ T) :
    follow e l y hy j u = f := by
  apply units_ext
  intro i
  rw [follow,atUnits_Y]
  apply Units.ext
  change e.symm (y u (j i) / l.val) = _
  simp only [hf, Function.comp_apply, hj, scale, mul_div_cancel_left₀ _ l.ne_zero,
    RingEquiv.symm_apply_apply]

omit [Fintype J] in
theorem along (e : K ≃+* ℂ) (l : ℂˣ) (y : I → J → ℂ) (hy : ∀ u i, y u i ≠ 0)
    (j : Fin s → J) (hc : ∀ i, Continuous fun u => y u i) (i : Fin s) :
    Continuous fun u => e (follow e l y hy j u (Y i)) := by
  simp only [follow,← push_val,atUnits_Y,unscale,Units.val_mk0,RingEquiv.apply_symm_apply]
  exact (hc _).div_const _
end RPH.Ordered
