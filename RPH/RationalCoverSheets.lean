module

public import RPH.RationalCoverPower
public import RPH.RationalCoverAction
public import RPH.LabelTransportRoots

@[expose] public section


/-! The power composite has the sheets indexed by a root and a choice of its lift.
The multiplication by a root of unity acts over the base and commutes with transport. -/
noncomputable section
open Polynomial Equiv
open RPH.LabelTransport
namespace RPH.RationalCover

variable {p q : ℂ[X]} {V : Finset ℂ} {N d : ℕ} {t : Base V} {I : Type*}

def raise (N : ℕ) (a : Total (power p N) (power q N) V) : Total p q V :=
  ⟨a.val ^ N, by
    have ha := a.property
    simpa only [locus, Set.mem_ofPred_eq, power_eval] using ha⟩

theorem raise_continuous : Continuous (raise (p := p) (q := q) (V := V) N) :=
  (continuous_subtype_val.pow N).subtype_mk _

theorem raise_projection (z : Total (power p N) (power q N) V) :
    projection p q V (raise N z) = projection (power p N) (power q N) V z := by
  apply Subtype.ext
  simp only [projection, raise, power_eval]

def raiseFiber (N : ℕ) (z : Fiber (power p N) (power q N) V t) : Fiber p q V t :=
  ⟨raise N z.val, (raise_projection _).trans z.property⟩

def values (e : I ≃ Fiber p q V t) (i : I) : ℂ := (e i).val.val

theorem values_ne (hz : AvoidZero p q V) (e : I ≃ Fiber p q V t) (i : I) :
    values e i ≠ 0 := hz (e i).val

def powerSheets (N : ℕ) (e : I ≃ Fiber p q V t) :
    Fiber (power p N) (power q N) V t ≃ RootSheets N (values e) where
  toFun a := ⟨(e.symm (raiseFiber N a), a.val.val), by
    dsimp only [values]
    rw [apply_symm_apply]
    rfl⟩
  invFun z := mkFiber t z.val.2 (by
    rw [power_eval, z.property]
    exact (e z.val.1).val.property.1) (by
    rw [power_eval, power_eval, z.property]
    exact fiber_eq t (e z.val.1))
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext
    refine Prod.ext (e.symm_apply_eq.mpr (fiber_ext z.property)) rfl

variable {ζ : ℂ}

def multiply (hζ : IsPrimitiveRoot ζ N) (a : Total (power p N) (power q N) V) :
    Total (power p N) (power q N) V :=
  ⟨ζ * a.val, by
    simpa only [locus, Set.mem_ofPred_eq, power_eval, mul_pow, hζ.pow_eq_one, one_mul]
      using a.property⟩

theorem multiply_projection (hζ : IsPrimitiveRoot ζ N)
    (z : Total (power p N) (power q N) V) :
    projection (power p N) (power q N) V (multiply hζ z) =
      projection (power p N) (power q N) V z := by
  apply Subtype.ext
  simp only [projection, multiply, power_eval, mul_pow, hζ.pow_eq_one, one_mul]

theorem deck_commutes [NeZero N] (h : Regular (power p N) (power q N) V d)
    (hζ : IsPrimitiveRoot ζ N) (e : I ≃ Fiber p q V t)
    (γ : FundamentalGroup (Base V) t) :
    Commute ((powerSheets N e).permCongr (h.covering.monodromyPerm t γ))
      (rotate hζ (values e)) :=
  commutes h.covering (multiply hζ)
    ((continuous_const.mul continuous_subtype_val).subtype_mk _)
    (multiply_projection hζ) _ _ (fun _ => rfl) γ

theorem raise_transport (h : Regular p q V d) {m : ℕ}
    (g : Regular (power p N) (power q N) V m) (γ : FundamentalGroup (Base V) t)
    (a : Fiber (power p N) (power q N) V t) :
    raiseFiber N (g.covering.monodromyPerm t γ a) =
      h.covering.monodromyPerm t γ (raiseFiber N a) :=
  Subtype.ext (transport g.covering h.covering (raise N) raise_continuous
    raise_projection γ.asHom a (raiseFiber N a) rfl)

end RPH.RationalCover
