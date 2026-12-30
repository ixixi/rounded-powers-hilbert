module

public import RPH.GroupGeometric
public import RPH.CriticalAffine
public import RPH.ConstantMove

@[expose] public section


/-! A parameter line in a larger rational function field. All parameters
except the one being varied remain independent constants. -/
noncomputable section
open Polynomial Cardinal RPH.Groups
open scoped Classical
namespace RPH.Joint
variable {k d : ℕ}

theorem independent_constants (k : ℕ) :
    ∃ x : Fin k → ℂ, AlgebraicIndependent ℚ x := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis ℚ ℂ
  have h : ℵ₀ < #ℂ := by rw [mk_complex]; exact aleph0_lt_continuum
  have hc := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ hs mk_le_aleph0 h
  obtain ⟨e⟩ := (show #(Fin k) ≤ #s from mk_le_aleph0.trans (h.trans_eq hc).le)
  exact ⟨_,hs.1.comp e e.injective⟩

def param (j : Fin k) : Functions k ℚ :=
  algebraMap (Params k ℚ) _ (MvPolynomial.X j)

theorem line_map {x : Fin k → ℂ} (hx : AlgebraicIndependent ℚ x) (j : Fin k) :
    ∃ f : Functions k ℚ →+* RatFunc ℂ,
      f (param j) = RatFunc.X ∧ ∀ i, i ≠ j → f (param i) = RatFunc.C (x i) := by
  let y (i : Fin k) : ℂ[X] := if i = j then X else C (x i)
  let g : Params k ℚ →+* ℂ[X] := (MvPolynomial.aeval y).toRingHom
  have he : (evalRingHom (x j)).comp g = (MvPolynomial.aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    intro i
    by_cases hi : i = j <;> simp [g,y,hi]
  have hi : Function.Injective g := by
    intro p q h
    apply hx
    exact (DFunLike.congr_fun he p).symm.trans
      ((congrArg (evalRingHom (x j)) h).trans (DFunLike.congr_fun he q))
  let G := (algebraMap ℂ[X] (RatFunc ℂ)).comp g
  have hG : Function.Injective G := (RatFunc.algebraMap_injective ℂ).comp hi
  refine ⟨IsFractionRing.lift hG,?_,?_⟩
  · rw [param,IsFractionRing.lift_algebraMap]
    simp [G,g,y,RatFunc.algebraMap_X]
  intro i h
  rw [param,IsFractionRing.lift_algebraMap]
  simp [G,g,y,h,RatFunc.algebraMap_C]

theorem factor_line {x : Fin k → ℂ} (f : Functions k ℚ →+* RatFunc ℂ)
    (hd : d+1 ≤ k) (hj : f (param ((Fin.last d).castLE hd)) = RatFunc.X)
    (hx : ∀ i, i ≠ (Fin.last d).castLE hd → f (param i) = RatFunc.C (x i))
    (c b : Fin (d+1) → ℤ) (u : ℤ) :
    (generic (factor hd c (offset b u))).map f =
      (Critical.form (d+1) (fun i : Fin d =>
        (c i.castSucc : ℂ) * x (i.castSucc.castLE hd) + (b i.castSucc : ℂ))).map RatFunc.C +
      C ((c (Fin.last d) : RatFunc ℂ) * RatFunc.X + (b (Fin.last d) : RatFunc ℂ) + (u : RatFunc ℂ)) := by
  unfold param at hj hx
  simp only [generic,factor,monic_map,Critical.form_map,map_add,map_mul,map_intCast]
  unfold monicFamily Critical.form Critical.tail
  rw [Fin.sum_univ_castSucc,← add_assoc]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : i.castSucc.castLE hd ≠ (Fin.last d).castLE hd :=
      fun e => Fin.castSucc_ne_last i (Fin.castLE_injective hd e)
    dsimp only
    rw [hx _ h]
    simp [offset,Nat.ne_of_lt i.isLt]
  · simp only [hj,offset,Fin.val_last,ite_true,Nat.sub_self,pow_zero,mul_one,
      Int.cast_add,add_assoc,map_add,map_mul,map_intCast]

theorem factor_constant {x : Fin k → ℂ} (f : Functions k ℚ →+* RatFunc ℂ)
    (j : Fin k) (hx : ∀ i, i ≠ j → f (param i) = RatFunc.C (x i))
    (hd : d ≤ k) (hlt : d ≤ j.val) (c b : Fin d → ℤ) :
    ((generic (factor hd c b)).map f).Splits := by
  let q := monicFamily (fun i : Fin d => (c i : ℂ) * x (i.castLE hd) + b i)
  have he : (generic (factor hd c b)).map f = q.map RatFunc.C := by
    unfold param at hx
    simp only [generic,factor,monic_map,map_add,map_mul,map_intCast,q]
    congr 1
    funext i
    have h : i.castLE hd ≠ j := fun e => (i.isLt.trans_le hlt).ne (congrArg Fin.val e)
    rw [hx _ h]
  rw [he]
  exact (IsAlgClosed.splits q).map RatFunc.C

end RPH.Joint
