module

public import RPH.HeightBigFibre

@[expose] public section


/-! Products with prescribed values in each tensor degree. -/
noncomputable section
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open scoped Classical TensorProduct
namespace RPH.ModelHeight.Fibre
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K Ω I : Type} [Field Ω] {X : Scheme.{0}} {x : X} {σ : O x →+* Ω}
    {H : X.Modules} (b : LocalEval (presheaf H) σ)

/-- Products of exactly n values of global sections. -/
inductive Product : ℕ → Ω → Prop
| one : Product 0 1
| step {n a} (ha : Product n a) (s : Γ(H,⊤)) :
    Product (n+1) (a * b.eval ⊤ trivial s)

theorem tensorPow_succ (H : X.Modules) (n : ℕ) :
    tensorPow H (n+1) = tensor (tensorPow H n) H := Function.iterate_succ_apply' _ _ _

/-- A single evaluation works simultaneously for all products of the given degree. -/
theorem realize (n : ℕ) :
    ∃ c : LocalEval (presheaf (tensorPow H n)) σ,
      ∀ a, Product b n a → ∃ s : Γ(tensorPow H n,⊤), c.eval ⊤ trivial s = a := by
  induction n with
  | zero =>
    refine ⟨unit σ,?_⟩
    intro a ha
    cases ha
    exact ⟨(1 : Γ(X,⊤)),map_one (scalar σ ⊤ trivial)⟩
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih
    rw [tensorPow_succ]
    refine ⟨(c.mul b).extend.localEval,?_⟩
    intro a ha
    cases ha with
    | step ht t =>
      obtain ⟨s,hs⟩ := hc _ ht
      refine ⟨sectionMap _ ⊤ (s ⊗ₜ[Γ(X,⊤)] t),?_⟩
      exact ((c.mul b).extend_germ ⊤ trivial (s ⊗ₜ[Γ(X,⊤)] t)).trans
        (congrArg (· * b.eval ⊤ trivial t) hs)

variable {b}
theorem Product.mul {n m : ℕ} {a z : Ω} (ha : Product b n a) (hz : Product b m z) :
    Product b (n+m) (a*z) := by
  induction hz with
  | one => simpa using ha
  | step h s ih => rw [← mul_assoc]; exact Product.step ih s

theorem Product.pow {a : Ω} (ha : Product b 1 a) (n : ℕ) : Product b n (a^n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ n ih => rw [pow_succ]; exact ih.mul ha

theorem Product.single (s : Γ(H,⊤)) : Product b 1 (b.eval ⊤ trivial s) := by
  simpa using (Product.step (Product.one (b := b)) s)

theorem Product.monomial [Fintype I] {u : I → Ω}
    (h : ∀ i, Product b 1 (u i)) (h₀ : Product b 1 1)
    (n : ℕ) (a : I → Fin (n+1)) :
    Product b ((Fintype.card I + 1) * n) (∏ i, u i ^ (a i).val) := by
  have hp (i : I) : Product b n (u i ^ (a i).val) := by
    have e : (a i).val + (n - (a i).val) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ (a i).isLt)
    simpa only [e,one_pow,mul_one] using ((h i).pow (a i).val).mul (h₀.pow (n - (a i).val))
  have hprod (s : Finset I) : Product b (s.card * n) (∏ i ∈ s, u i ^ (a i).val) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.card_empty,zero_mul,Finset.prod_empty]; exact .one
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi,Finset.prod_insert hi,add_mul,one_mul,add_comm]
      exact (hp i).mul ih
  rw [add_mul,one_mul]
  simpa only [one_pow,mul_one,Finset.card_univ] using (hprod Finset.univ).mul (h₀.pow n)

variable [Field K] [Algebra K Ω] {π : X ⟶ sp K}
    (y : sp Ω ⟶ X) (hy : y ≫ π = spMap (algebraMap K Ω))
abbrev evalAt (y : sp Ω ⟶ X) : O (supp y) →+* Ω := (Scheme.stalkClosedPointTo y).hom

include hy in
theorem evalAt_const (a : K) :
    scalar (evalAt y) ⊤ trivial (π.appTop ((Scheme.ΓSpecIso (.of K)).inv a)) = algebraMap K Ω a := by
  have h : (Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫ X.presheaf.germ ⊤ _ trivial ≫
      Scheme.stalkClosedPointTo y = CommRingCat.ofHom (algebraMap K Ω) := by
    have he := Scheme.germ_stalkClosedPointTo_Spec (CommRingCat.ofHom (algebraMap K Ω))
    rw [← show y ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) from hy,
      Scheme.stalkClosedPointTo_comp] at he
    erw [Scheme.Hom.germ_stalkMap_assoc] at he
    rw [Iso.inv_comp_eq]
    exact he
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) a

def globalMap (c : LocalEval (presheaf H) (evalAt y)) :
    letI := globals π H
    Γ(H,⊤) →ₗ[K] Ω :=
  letI := globals π H
  { toFun := c.eval ⊤ trivial
    map_add' := map_add _
    map_smul' := by
      intro r s
      exact (c.smul ⊤ trivial (π.appTop ((Scheme.ΓSpecIso (.of K)).inv r)) s).trans
        ((congrArg (· * c.eval ⊤ trivial s) (evalAt_const y hy r)).trans
          (Algebra.smul_def r _).symm) }

def normalized (b : StalkCoordinates H) (s₀ : Γ(H,⊤)) : LocalEval (presheaf H) (evalAt y) :=
  let e : Eval (presheaf H) (evalAt y) :=
    { eval := (AddMonoidHom.mulLeft ((value b s₀ y trivial)⁻¹)).comp
        ((evalAt y).toAddMonoidHom.comp (b _).toLinearMap.toAddMonoidHom)
      smul := by
        intro r s
        change _ * evalAt y (b _ (r • s)) = _ * (_ * evalAt y (b _ s))
        erw [map_smul (b (supp y)) r s,smul_eq_mul,map_mul,mul_left_comm]
        rfl }
  e.localEval

theorem normalized_eval (b : StalkCoordinates H) (s₀ s : Γ(H,⊤)) :
    (normalized y b s₀).eval ⊤ trivial s = value b s y trivial / value b s₀ y trivial := by
  rw [div_eq_mul_inv,mul_comm]
  rfl

end RPH.ModelHeight.Fibre
