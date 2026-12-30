module

public import RPH.HeightBigRatios
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Sym.Card

@[expose] public section


/-! Sections indexed by all monomials of total degree at most m.
The unused degree is supplied by the common denominator. -/
noncomputable section
open Filter CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open scoped Classical TensorProduct
namespace RPH.ModelHeight
open Fibre
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
namespace TotalDegree

abbrev Exponent (I : Type) [Fintype I] (m : ℕ) := {a : I → ℕ // ∑ i, a i ≤ m}

variable {I : Type} [Fintype I] {m : ℕ}

/-- The slack coordinate at `none` records the exponent of the denominator. -/
def homogenize (I : Type) [Fintype I] (m : ℕ) :
    Exponent I m ≃ {a : Option I → ℕ // ∑ i, a i = m} where
  toFun a := ⟨fun i => i.elim (m - ∑ j, a.val j) a.val, by
    rw [Fintype.sum_option]
    exact Nat.sub_add_cancel a.property⟩
  invFun a := ⟨fun i => a.val (some i), by
    have h := a.property
    rw [Fintype.sum_option] at h
    exact (Nat.le_add_left _ _).trans h.le⟩
  left_inv _ := rfl
  right_inv a := by
    apply Subtype.ext
    funext i
    cases i with
    | some i => rfl
    | none =>
      have h := a.property
      rw [Fintype.sum_option] at h
      change m - ∑ i, a.val (some i) = a.val none
      omega

def symEquiv (I : Type) [Fintype I] (m : ℕ) : Exponent I m ≃ Sym (Option I) m :=
  (homogenize I m).trans (Sym.equivNatSumOfFintype _ _).symm

instance exponentFintype (I : Type) [Fintype I] (m : ℕ) : Fintype (Exponent I m) :=
  Fintype.ofEquiv _ (symEquiv I m).symm

theorem card (I : Type) [Fintype I] (m : ℕ) :
    Fintype.card (Exponent I m) = (m + Fintype.card I).choose (Fintype.card I) := by
  rw [Fintype.card_congr (symEquiv I m), Sym.card_sym_eq_choose, Fintype.card_option,
    show Fintype.card I + 1 + m - 1 = m + Fintype.card I by omega, Nat.choose_symm_add]

theorem lower (I : Type) [Fintype I] (m : ℕ) {d : ℕ} (hd : d ≤ Fintype.card I) :
    m ^ d ≤ (Fintype.card I).factorial * Fintype.card (Exponent I m) := by
  rw [card, ← Nat.ascFactorial_eq_factorial_mul_choose]
  exact (Nat.pow_le_pow_left (Nat.le_succ m) d).trans
    ((Nat.pow_le_pow_right (Nat.succ_pos m) hd).trans (Nat.pow_succ_le_ascFactorial _ _))

theorem independent {K Ω : Type} [Field K] [CommRing Ω] [Algebra K Ω] {u : I → Ω}
    (hu : AlgebraicIndependent K u) (m : ℕ) :
    LinearIndependent K (fun a : Exponent I m => ∏ i, u i ^ a.val i) := by
  let e (a : Exponent I m) (i : I) : Fin (m+1) :=
    ⟨a.val i, Nat.lt_succ_of_le ((Finset.single_le_sum (f := a.val) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans a.property)⟩
  have he : Function.Injective e := by
    intro a b h
    exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))
  exact (monomial_independent hu m).comp e he

/-- A fixed ordering of the factors of the homogeneous product. -/
def factors {α : Type} (s₀ : α) (s : I → α) (a : Exponent I m) : List α :=
  List.replicate (m - ∑ i, a.val i) s₀ ++
    Finset.univ.toList.flatMap (fun i => List.replicate (a.val i) (s i))

theorem length_factors {α : Type} (s₀ : α) (s : I → α) (a : Exponent I m) :
    (factors s₀ s a).length = m := by
  simp only [factors, List.length_append, List.length_replicate, List.length_flatMap,
    Finset.sum_map_toList]
  exact Nat.sub_add_cancel a.property

theorem prod_factors {α Ω : Type} [CommMonoid Ω] (g : α → Ω)
    (s₀ : α) (s : I → α) (a : Exponent I m) :
    ((factors s₀ s a).map g).prod = g s₀ ^ (m - ∑ i, a.val i) * ∏ i, g (s i) ^ a.val i := by
  simp only [factors, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
    List.map_flatten, List.flatMap_def, List.prod_flatten, List.map_map, Function.comp_def,
    Finset.prod_map_toList]

variable {X : Scheme.{0}} {H F L : X.Modules} {Ω : Type} [Field Ω] {x : X} {σ : O x →+* Ω}

/-- Multiplication by a single global section, followed by sheafification. -/
def tensorStep (e : L = tensor F H) (s : Γ(F,⊤)) (t : Γ(H,⊤)) : Γ(L,⊤) := by
  subst L
  exact sectionMap (prodPre (presheaf F) (presheaf H)) ⊤ (s ⊗ₜ[Γ(X,⊤)] t)

theorem tensorStep_eval (e : L = tensor F H)
    (c : LocalEval (presheaf F) σ) (b : LocalEval (presheaf H) σ) :
    ∃ d : LocalEval (presheaf L) σ, ∀ (s : Γ(F,⊤)) (t : Γ(H,⊤)),
      d.eval ⊤ trivial (tensorStep e s t) = c.eval ⊤ trivial s * b.eval ⊤ trivial t := by
  subst L
  refine ⟨(c.mul b).extend.localEval, fun s t => ?_⟩
  exact (c.mul b).extend_germ ⊤ trivial (s ⊗ₜ[Γ(X,⊤)] t)

/-- Tensor an ordered list of sections, starting with the unit section. -/
def ofList : ∀ (n : ℕ) (l : List Γ(H,⊤)), l.length = n → Γ(tensorPow H n,⊤)
  | 0, _, _ => (1 : Γ(X,⊤))
  | _ + 1, [], h => by contradiction
  | n + 1, t :: l, h =>
    tensorStep (tensorPow_succ H n) (ofList n l (Nat.succ.inj h)) t

theorem ofList_eval (b : LocalEval (presheaf H) σ) (n : ℕ) :
    ∃ c : LocalEval (presheaf (tensorPow H n)) σ, ∀ (l : List Γ(H,⊤)) (h : l.length = n),
      c.eval ⊤ trivial (ofList n l h) = (l.map (b.eval ⊤ trivial)).prod := by
  induction n with
  | zero =>
    refine ⟨unit σ, ?_⟩
    intro l h
    cases l with
    | nil => exact map_one (scalar σ ⊤ trivial)
    | cons => contradiction
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨d,hd⟩ := tensorStep_eval (tensorPow_succ H n) c b
    refine ⟨d, ?_⟩
    intro l h
    cases l with
    | nil => contradiction
    | cons t l => erw [ofList, hd, hc, List.map_cons, List.prod_cons, mul_comm]

/-- The homogeneous section with exponents `a`, padded by copies of `s₀`. -/
def monomial (s₀ : Γ(H,⊤)) (s : I → Γ(H,⊤)) (m : ℕ) (a : Exponent I m) :
    Γ(tensorPow H m,⊤) :=
  ofList m (factors s₀ s a) (length_factors s₀ s a)

/-- Evaluation of every homogeneous section in the same fibre coordinates. -/
theorem eval_monomials (b : LocalEval (presheaf H) σ)
    (s₀ : Γ(H,⊤)) (s : I → Γ(H,⊤)) (m : ℕ) :
    ∃ c : LocalEval (presheaf (tensorPow H m)) σ, ∀ a : Exponent I m,
      c.eval ⊤ trivial (monomial s₀ s m a) =
        b.eval ⊤ trivial s₀ ^ (m - ∑ i, a.val i) * ∏ i, b.eval ⊤ trivial (s i) ^ a.val i := by
  obtain ⟨c,hc⟩ := ofList_eval b m
  exact ⟨c, fun a => (hc _ (length_factors s₀ s a)).trans (prod_factors _ s₀ s a)⟩

variable {K : Type} [Field K] [Algebra K Ω] {π : X ⟶ sp K}

theorem independent_sections (y : sp Ω ⟶ X) (hy : y ≫ π = spMap (algebraMap K Ω))
    (b : StalkCoordinates H) (s₀ : Γ(H,⊤)) (s : I → Γ(H,⊤))
    (h₀ : value b s₀ y trivial ≠ 0)
    (h : AlgebraicIndependent K (fun i => value b (s i) y trivial / value b s₀ y trivial))
    (m : ℕ) :
    letI := globals π (tensorPow H m)
    LinearIndependent K (monomial s₀ s m) := by
  let := globals π (tensorPow H m)
  obtain ⟨c,hc⟩ := eval_monomials (normalized y b s₀) s₀ s m
  apply LinearIndependent.of_comp (globalMap y hy c)
  have he : globalMap y hy c ∘ monomial s₀ s m =
      fun a : Exponent I m => ∏ i, (value b (s i) y trivial / value b s₀ y trivial) ^ a.val i := by
    funext a
    refine (hc a).trans ?_
    simp only [normalized_eval, div_self h₀, one_pow, one_mul]
  rw [he]
  exact independent h m

/-- Any family of distinct exponent vectors with the given total degree bound. -/
theorem independent_family {J : Type} (y : sp Ω ⟶ X) (hy : y ≫ π = spMap (algebraMap K Ω))
    (b : StalkCoordinates H) (s₀ : Γ(H,⊤)) (s : I → Γ(H,⊤))
    (h₀ : value b s₀ y trivial ≠ 0)
    (h : AlgebraicIndependent K (fun i => value b (s i) y trivial / value b s₀ y trivial))
    (m : ℕ) (a : J → I → ℕ) (ha : Function.Injective a) (hm : ∀ j, ∑ i, a j i ≤ m) :
    letI := globals π (tensorPow H m)
    LinearIndependent K (fun j => monomial s₀ s m ⟨a j, hm j⟩) := by
  let := globals π (tensorPow H m)
  exact (independent_sections y hy b s₀ s h₀ h m).comp (fun j => ⟨a j, hm j⟩)
    (fun _ _ h' => ha (congrArg Subtype.val h'))

end TotalDegree

variable {K Ω I : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    {X : Scheme.{0}} {π : X ⟶ sp K} [AlgebraicGeometry.IsIntegral X] [IsProper π]
    {H : X.Modules}

/-- All monomials of total degree at most m give independent sections in degree m.
With r ratios, their number is (m+r choose r) in every degree. -/
theorem big_of_total_ratios [Fintype I] (setup : Setup) (hh : IsLine H)
    (hd : topologicalKrullDim X ≤ Fintype.card I)
    (y : sp Ω ⟶ X) (hy : y ≫ π = spMap (algebraMap K Ω))
    (b : StalkCoordinates H) (s₀ : Γ(H,⊤)) (s : I → Γ(H,⊤))
    (h₀ : value b s₀ y trivial ≠ 0)
    (h : AlgebraicIndependent K (fun i => value b (s i) y trivial / value b s₀ y trivial)) :
    Big π H := by
  obtain ⟨d,hd'⟩ := (setup.variety π).dim
  have hdI : d ≤ Fintype.card I := by rw [hd'] at hd; exact_mod_cast hd
  apply big_of_sections π H setup hh d hd' (Fintype.card I).factorial
  rw [frequently_atTop]
  intro m
  let := globals π (tensorPow H m)
  exact ⟨m, le_rfl, TotalDegree.Exponent I m, inferInstance, TotalDegree.monomial s₀ s m,
    TotalDegree.independent_sections y hy b s₀ s h₀ h m, TotalDegree.lower I m hdI⟩

end RPH.ModelHeight
