module

public import RPH.Powers
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Homotopy.Product

@[expose] public section


/-! The fundamental group of the complex torus times affine space,
computed by lifting the coordinate loops through the exponential. -/
noncomputable section
open scoped Classical unitInterval
open Path.Homotopic Multiplicative
namespace RPH.Splitting

abbrev Punctured := {z : ℂ // z ≠ 0}
abbrev Space (s l : ℕ) := (Fin s → Punctured) × (Fin l → ℂ)
def origin (s l : ℕ) : Space s l := (fun _ => ⟨1,one_ne_zero⟩,0)
abbrev Loops (s l : ℕ) := FundamentalGroup (Space s l) (origin s l)
abbrev unitPoint : Punctured := ⟨1,one_ne_zero⟩
abbrev period : ℂ := 2 * Real.pi * Complex.I

theorem period_ne_zero : period ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

def winding : FundamentalGroup Punctured unitPoint ≃* Multiplicative ℤ :=
  (Complex.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv (x := unitPoint)
    ⟨0,Subtype.ext Complex.exp_zero⟩).trans <|
    MulOpposite.opMulEquiv.symm.trans
      (AddSubgroup.zmultiplesEquivInt period_ne_zero).toMultiplicative

def turn (m : ℤ) : Path unitPoint unitPoint where
  toFun t := ⟨Complex.exp ((t : ℝ) * (m * period)),Complex.exp_ne_zero _⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp [period,Complex.exp_int_mul_two_pi_mul_I])

theorem winding_turn (m : ℤ) :
    winding (FundamentalGroup.fromPath (.mk (turn m))) = ofAdd m := by
  let f : C(I, ℂ) := ⟨fun t => (t : ℝ) * (m * period),by fun_prop⟩
  have h : Complex.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite
      (x := unitPoint) ⟨0,Subtype.ext Complex.exp_zero⟩ (.of (.mk (turn m))) =
        .op (.ofAdd ⟨m • period,m,rfl⟩) :=
    Complex.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite_apply_mk_eq
      (Γ := f) rfl (by simp [f]) (by simp [f,zsmul_eq_mul])
  change MulOpposite.opMulEquiv.symm.trans
    (AddSubgroup.zmultiplesEquivInt period_ne_zero).toMultiplicative
    (Complex.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite
      (x := unitPoint) ⟨0,Subtype.ext Complex.exp_zero⟩ (.of (.mk (turn m)))) = _
  rw [h]
  exact congrArg ofAdd (AddSubgroup.zmultiplesEquivInt_apply_zsmul period_ne_zero m)

variable {s l : ℕ}

def coordinate (l : ℕ) (i : Fin s) : C(Space s l, Punctured) :=
  ⟨fun x => x.1 i,by fun_prop⟩

def index (s l : ℕ) : Loops s l →* Lattice s where
  toFun γ := ofAdd fun i => (winding (FundamentalGroup.map (coordinate l i) (origin s l) γ)).toAdd
  map_one' := by apply Multiplicative.toAdd.injective; funext i; simp; exact map_one winding
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    funext i
    simp [Pi.add_apply]
    exact congrArg Multiplicative.toAdd (map_mul winding _ _)

theorem index_injective (s l : ℕ) : Function.Injective (index s l) := by
  intro γ δ h
  let hγ := γ.toPath
  let hδ := δ.toPath
  have hh (i : Fin s) : proj i (projLeft hγ) = proj i (projLeft hδ) := by
    have hi := congrArg (fun z : Lattice s => z.toAdd i) h
    have he : FundamentalGroup.map (coordinate l i) (origin s l) γ =
        FundamentalGroup.map (coordinate l i) (origin s l) δ :=
      winding.injective (Multiplicative.toAdd.injective hi)
    have hh (p : Loops s l) : proj i (projLeft p.toPath) =
        (FundamentalGroup.map (coordinate l i) (origin s l) p).toPath := by
      change (p.toPath.map (ContinuousMap.fst)).map ⟨_,continuous_apply i⟩ =
        p.toPath.map (coordinate l i)
      rw [← Path.Homotopic.Quotient.map_comp]
      rfl
    exact (hh γ).trans ((congrArg FundamentalGroup.toPath he).trans (hh δ).symm)
  have hh' : projLeft hγ = projLeft hδ := by
    rw [← pi_proj (projLeft hγ),← pi_proj (projLeft hδ)]
    exact congrArg pi (funext hh)
  have ht : projRight hγ = projRight hδ := Subsingleton.elim _ _
  have hc : hγ = hδ := by
    exact (prod_projLeft_projRight hγ).symm.trans
      ((congrArg₂ prod hh' ht).trans (prod_projLeft_projRight hδ))
  exact congrArg FundamentalGroup.fromPath hc

def turns (l : ℕ) (u : Fin s → ℤ) : Path (origin s l) (origin s l) :=
  (Path.pi fun i => turn (u i)).prod (Path.refl 0)

theorem index_turns (l : ℕ) (u : Fin s → ℤ) :
    index s l (FundamentalGroup.fromPath (.mk (turns l u))) = ofAdd u := by
  apply Multiplicative.toAdd.injective
  funext i
  exact congrArg Multiplicative.toAdd (winding_turn (u i))

def latticeEquiv (s l : ℕ) : Loops s l ≃* Lattice s :=
  MulEquiv.ofBijective (index s l) ⟨index_injective s l,
    fun x => ⟨_,index_turns l x.toAdd⟩⟩

def powerMap (s l n : ℕ) : C(Space s l,Space s l) :=
  ⟨fun x => (fun i => ⟨(x.1 i).val ^ n,pow_ne_zero _ (x.1 i).property⟩, x.2),by fun_prop⟩

theorem power_origin (s l n : ℕ) : powerMap s l n (origin s l) = origin s l :=
  Prod.ext (funext fun _ => Subtype.ext (one_pow _)) rfl

def onLoops (s l n : ℕ) : Loops s l →* Loops s l :=
  FundamentalGroup.mapOfEq (powerMap s l n) (power_origin s l n)

theorem power_turns (l n : ℕ) (u : Fin s → ℤ) :
    onLoops s l n (FundamentalGroup.fromPath (.mk (turns l u))) =
      FundamentalGroup.fromPath (.mk (turns l (n • u))) := by
  rw [onLoops,FundamentalGroup.mapOfEq_apply]
  apply congrArg (FundamentalGroup.fromPath (x := origin s l))
  apply congrArg Path.Homotopic.Quotient.mk
  ext t
  · rename_i i
    change Complex.exp ((t : ℝ) * (u i * period)) ^ n =
      Complex.exp ((t : ℝ) * (↑((n • u) i) * period))
    rw [← Complex.exp_nat_mul,Pi.smul_apply,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast]
    congr 1
    ring
  · rfl

theorem power_index (n : ℕ) (γ : Loops s l) :
    index s l (onLoops s l n γ) = ofAdd (n • (index s l γ).toAdd) := by
  let u := (index s l γ).toAdd
  have h : γ = FundamentalGroup.fromPath (.mk (turns l u)) :=
    index_injective s l (index_turns l u).symm
  conv_lhs => rw [h,power_turns,index_turns]

theorem trivial_action {ι : Type} [Fintype ι] (ρ : Loops s l →* Equiv.Perm ι) :
    ∃ n : ℕ, 0 < n ∧ ∀ γ, ρ (onLoops s l n γ) = 1 := by
  obtain ⟨n,hn,h⟩ := common_power_trivial (ρ.comp (latticeEquiv s l).symm.toMonoidHom)
  refine ⟨n,hn,fun γ => ?_⟩
  have he : (latticeEquiv s l).symm (ofAdd (n • (index s l γ).toAdd)) = onLoops s l n γ :=
    (latticeEquiv s l).symm_apply_eq.mpr (power_index _ _).symm
  exact (congrArg ρ he.symm).trans (h (index s l γ).toAdd)

end RPH.Splitting
