module

public import RPH.JointSwap
public import RPH.FreeClosureSpec

@[expose] public section

/-! The diagonal of two roots dominates every lower-degree parameter space. -/
noncomputable section
open Polynomial Equiv RPH.Groups
open scoped Classical
namespace RPH.Joint

variable {k d n : ℕ} {K : Type} [Field K] [CharZero K]

def Good (a b : Fin k) (P : Family k ℚ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (x : Fin k → K),
    x a = x b ∧ (P.map (MvPolynomial.aeval x).toRingHom).Separable

theorem injective_affine (f : Params n ℚ →ₐ[ℚ] K)
    (c b : Fin n → ℤ) (hc : ∀ i, c i ≠ 0)
    (h : AlgebraicIndependent ℚ (fun i => (c i : K) * f (MvPolynomial.X i) + b i)) :
    Function.Injective f := by
  let g : Params n ℚ →ₐ[ℚ] Params n ℚ := MvPolynomial.aeval (affine c b)
  let u : Fin n → Params n ℚ := fun i =>
    MvPolynomial.C (c i : ℚ)⁻¹ * (MvPolynomial.X i - (b i : Params n ℚ))
  let t : Params n ℚ →ₐ[ℚ] Params n ℚ := MvPolynomial.aeval u
  have he : g.comp t = AlgHom.id ℚ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    have gx : g (MvPolynomial.X i) = affine c b i := MvPolynomial.aeval_X _ _
    have gc (x : ℚ) : g (MvPolynomial.C x) = MvPolynomial.C x := MvPolynomial.aeval_C _ _
    have hci : (c i : ℚ) ≠ 0 := by exact_mod_cast hc i
    rw [AlgHom.comp_apply,show t (MvPolynomial.X i) = u i from MvPolynomial.aeval_X _ _]
    dsimp only [u]
    rw [map_mul,gc,map_sub,gx,map_intCast,affine,map_intCast,map_intCast,
      add_sub_cancel_right,← mul_assoc,← map_intCast (MvPolynomial.C : ℚ →+* Params n ℚ),
      ← map_mul,inv_mul_cancel₀ hci,map_one,one_mul,AlgHom.id_apply]
  have hf : f.comp g = MvPolynomial.aeval
      (fun i => (c i : K) * f (MvPolynomial.X i) + b i) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,show g (MvPolynomial.X i) = affine c b i from MvPolynomial.aeval_X _ _,
      affine,map_intCast,map_intCast,map_add,map_mul,map_intCast,map_intCast,MvPolynomial.aeval_X]
  have hi : Function.Injective (f.comp g) := by rw [hf]; exact h
  have e (p) : g (t p) = p := DFunLike.congr_fun he p
  intro p q h'
  have hp : t p = t q := hi (by rw [AlgHom.comp_apply,AlgHom.comp_apply,e,e,h'])
  rw [← e p,← e q,hp]

theorem lower_good (hd : d ≤ k) (hn : n ≤ k) (hn' : 0 < n) (hlt : n < d)
    (c b : Fin d → ℤ) (hc : ∀ i, c i ≠ 0)
    (c' b' : Fin n → ℤ) (hc' : ∀ i, c' i ≠ 0)
    (i j : Fin d) (hij : i ≠ j) :
    Good (i.castLE hd) (j.castLE hd) ((factor hn c' b').map (model hd c b).toRingHom) := by
  cases d with
  | zero => omega
  | succ s =>
    obtain ⟨v,hv,hi⟩ := FreeClosure.diagonal_independent (show n ≤ s by omega) i j hij
    let L := Coordinate.F s
    let x : Fin k → L := Function.extend (Fin.castLE hd) v (fun _ => 0)
    have hx : x ∘ Fin.castLE hd = v := _root_.funext ((Fin.castLE_injective hd).extend_apply v (fun _ => (0 : L)))
    refine ⟨L,inferInstance,inferInstance,x,(congrFun hx i).trans
      (hv.trans (congrFun hx j).symm),?_⟩
    let t : Params n ℚ →ₐ[ℚ] Params k ℚ := MvPolynomial.rename (Fin.castLE hn)
    let f := (MvPolynomial.aeval x).comp ((model hd c b).comp t)
    have hnd : n ≤ s+1 := by omega
    let π := Fin.castLE hnd
    have hf : Function.Injective f := by
      apply injective_affine f (c ∘ π) (b ∘ π) (fun a => hc _)
      have eq : (fun a => ((c ∘ π) a : L) * f (MvPolynomial.X a) + (b ∘ π) a) =
          Newton.first n (Newton.E v) := by
        funext a
        have hci : (c (π a) : L) ≠ 0 := by exact_mod_cast hc (π a)
        have hX : t (MvPolynomial.X a) = MvPolynomial.X ((π a).castLE hd) :=
          MvPolynomial.rename_X _ _
        simp only [f,Function.comp_apply,AlgHom.comp_apply,hX,model_first,map_mul,
          map_sub,map_intCast,MvPolynomial.aeval_C,map_inv₀,elem_eval,hx]
        rw [← mul_assoc,mul_inv_cancel₀ hci,one_mul,sub_add_cancel,Newton.first,Newton.E,
          ← MvPolynomial.aeval_map_algebraMap ℂ v,MvPolynomial.map_esymm]
        rfl
      rw [eq]
      exact hi.restrictScalars (algebraMap ℚ ℂ).injective
    have he : factor hn c' b' = (monicFamily (affine c' b')).map t.toRingHom := by
      rw [factor,monic_map]
      simp [t,affine]
    rw [he,map_map,map_map]
    let P := monicFamily (affine c' b')
    have hp : 1 ≤ P.natDegree := by rw [show P.natDegree = n from (affine_full c' b' hc').1]; exact hn'
    have hne := certificate_ne P hp (affine_full c' b' hc').2.1
    exact ((certificate_test P f.toRingHom hp).mp
      ((map_ne_zero_iff f.toRingHom hf).mpr hne)).2

end RPH.Joint
