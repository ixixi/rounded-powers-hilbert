module

public import RPH.HeightBig
public import RPH.HeightBigPower

@[expose] public section


/-! A finite collection of sections with sufficiently many algebraically
independent ratios at one field-valued point witnesses bigness. -/
noncomputable section
open Filter CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open scoped Classical
namespace RPH.ModelHeight
open Fibre
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K Ω I : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    {X : Scheme.{0}} {π : X ⟶ sp K} [AlgebraicGeometry.IsIntegral X] [IsProper π]
    {H : X.Modules}

theorem big_of_ratios [Fintype I] (setup : Setup) (hh : IsLine H)
    (hd : topologicalKrullDim X ≤ Fintype.card I)
    (y : sp Ω ⟶ X) (hy : y ≫ π = spMap (algebraMap K Ω))
    (b : StalkCoordinates H) (s₀ : Γ(H,⊤)) (s : I → Γ(H,⊤))
    (h₀ : value b s₀ y trivial ≠ 0)
    (h : AlgebraicIndependent K (fun i => value b (s i) y trivial / value b s₀ y trivial)) :
    Big π H := by
  obtain ⟨d,hd'⟩ := (setup.variety π).dim
  have hdI : d ≤ Fintype.card I := by rw [hd'] at hd; exact_mod_cast hd
  let u (i : I) := value b (s i) y trivial / value b s₀ y trivial
  let B := normalized y b s₀
  have hB : Fibre.Product B 1 1 := by
    have h' : B.eval ⊤ trivial s₀ = 1 :=
      (normalized_eval y b s₀ s₀).trans (div_self h₀)
    exact h' ▸ (Fibre.Product.single (b := B) s₀)
  have hBu (i : I) : Fibre.Product B 1 (u i) := by
    rw [show u i = B.eval ⊤ trivial (s i) from (normalized_eval y b s₀ _).symm]
    exact .single _
  apply big_of_sections π H setup hh d hd' ((Fintype.card I + 1)^d)
  rw [frequently_atTop]
  intro n
  refine ⟨(Fintype.card I + 1)*n,Nat.le_mul_of_pos_left _ (Nat.succ_pos _),?_⟩
  obtain ⟨c,hc⟩ := realize B ((Fintype.card I + 1)*n)
  choose t ht using fun a => hc _ (Fibre.Product.monomial hBu hB n a)
  let := globals π (tensorPow H ((Fintype.card I + 1)*n))
  refine ⟨I → Fin (n+1),inferInstance,t,?_,?_⟩
  · apply LinearIndependent.of_comp (globalMap y hy c)
    rw [show globalMap y hy c ∘ t = fun a : I → Fin (n+1) => ∏ i, u i ^ (a i).val
      from funext ht]
    exact monomial_independent h n
  · rw [mul_pow,Fintype.card_fun,Fintype.card_fin]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ n) d).trans
      (Nat.pow_le_pow_right (Nat.succ_pos n) hdI))

end RPH.ModelHeight
