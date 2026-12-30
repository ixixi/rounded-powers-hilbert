module

public import RPH.OrderedSmallFieldGeneric

@[expose] public section


/-! The leading coefficients, remaining variables, prescribed constant
term and product of lifts in a single coefficient ring. -/
noncomputable section
namespace RPH.Ordered.SmallField
open Geometric Polynomial
variable {d s : ℕ} {S K : Type} [Field S] [Field K]

def family (hd : d ≤ s) (z : Fin d → K) (c : Option K) : (Residual d s K)[X] :=
  match c with
  | none => Groups.monicFamily (values hd z)
  | some a => Groups.monicFamily (Fin.snoc (values hd z) (MvPolynomial.C a))

theorem family_monic (hd : d ≤ s) (hs : 0 < s) (z : Fin d → K) (c : Option K) :
    (family hd z c).Monic := by
  cases c
  · exact (Joint.shape hs _).1
  · exact (Joint.shape (Nat.succ_pos s) _).1

theorem family_map (hd : d ≤ s) (z : Fin d → K) (c : Option K) (u : K →+* S) :
    (family hd z c).map (MvPolynomial.map u) = family hd (u ∘ z) (c.map u) := by
  cases c with
  | none =>
    simp only [family,Groups.monic_map,Option.map_none]
    exact congrArg Groups.monicFamily (values_map hd z u)
  | some a =>
    simp only [family,Groups.monic_map,Option.map_some]
    congr 1
    funext i
    cases i using Fin.lastCases with
    | last => simp
    | cast i =>
      simp only [Fin.snoc_castSucc]
      exact congrFun (values_map hd z u) i

theorem family_ordinary (hd : d ≤ s) (j : Params d ℂ →+* S) :
    (ordinary s).map (freeze hd j) = family hd (j ∘ MvPolynomial.X) none := by
  rw [ordinary_image,values_freeze]
  rfl

theorem family_fixed (hd : d ≤ s) (j : Params d ℂ →+* S) (c : ℂ) :
    (fixed s c).map (freeze hd j) =
      family hd (j ∘ MvPolynomial.X) (some (j (MvPolynomial.C c))) := by
  rw [fixed_image,values_freeze,freeze_C]
  rfl

def productUnit (d s : ℕ) (l ρ : Kˣ) : (Residual d s K)ˣ :=
  Units.map MvPolynomial.C.toMonoidHom (l ^ (s+1) * ρ)

theorem productUnit_map (d s : ℕ) (l ρ : Kˣ) (u : K →+* S) :
    Units.map (MvPolynomial.map u).toMonoidHom (productUnit d s l ρ) =
      productUnit d s (Units.map u.toMonoidHom l) (Units.map u.toMonoidHom ρ) := by
  apply Units.ext
  change MvPolynomial.map u (MvPolynomial.C ((l : K)^(s+1) * ρ)) =
    MvPolynomial.C (u l ^ (s+1) * u ρ)
  rw [MvPolynomial.map_C,map_mul,map_pow]

theorem productUnit_freeze (hd : d ≤ s) (j : Params d ℂ →+* S) (l ρ : ℂˣ) :
    Units.map (freeze hd j).toMonoidHom (fullProduct s l ρ) =
      productUnit d s (Units.map (j.comp MvPolynomial.C).toMonoidHom l)
        (Units.map (j.comp MvPolynomial.C).toMonoidHom ρ) := by
  apply Units.ext
  change freeze hd j (MvPolynomial.C ((l : ℂ)^(s+1) * ρ)) =
    MvPolynomial.C (j (MvPolynomial.C l) ^ (s+1) * j (MvPolynomial.C ρ))
  rw [freeze_C,map_mul,map_pow,map_mul,map_pow]

theorem avoid_map {A B : Type} [CommRing A] [CommRing B] [Nontrivial B]
    {p : A[X]} (hm : p.Monic) (b : Bool) (f : A →+* B) :
    f (avoid b p) = avoid b (p.map f) := by
  unfold avoid
  rw [map_mul, ← resultant_map_map, hm.natDegree_map,derivative_map]
  cases b
  · simp only [Bool.false_eq_true,ite_false,← eval_map_apply,map_zero]
  · simp only [ite_true,map_mul,← eval_map_apply,map_neg,map_ofNat]

end RPH.Ordered.SmallField
