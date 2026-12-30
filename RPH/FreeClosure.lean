module

public import RPH.FreeClosureInv

@[expose] public section


/-! Algebraic closure of the free coefficient field in the generic
ordered root field, including every common power substitution. -/
noncomputable section
open scoped Classical
open MvPolynomial
namespace RPH.FreeClosure
open Coordinate Newton StandardSums ClosedFibres

variable {s d N : ℕ}

/-- A polynomial in independent coordinates, algebraic over an initial
segment, only depends on that segment. -/
theorem prefix_descent {R : Type} [CommRing R] [Algebra ℂ R] (x : Fin s → R)
    (hx : AlgebraicIndependent ℂ x) (hd : d ≤ s) (p : Params s ℂ)
    (hp : Over (x ∘ Fin.castLE hd) (aeval x p)) :
    ∃ q : Params d ℂ, aeval (x ∘ Fin.castLE hd) q = aeval x p := by
  let e := Fin.castLE hd
  let y : Fin d → Params s ℂ := X ∘ e
  let f : Params s ℂ →ₐ[ℂ] Params d ℂ :=
    aeval fun i => if h : i.val < d then X ⟨i.val,h⟩ else 0
  have he : f ∘ y = X := by
    funext i
    simp [y,f,e,i.isLt]
  have hxy : aeval (R := ℂ) x ∘ y = x ∘ e := by
    funext i
    simp [y]
  have h : Over y p := by
    apply over_of_map (aeval x) hx
    rw [hxy]
    exact hp
  have hfe : f.comp (rename e) = AlgHom.id ℂ _ := by
    apply algHom_ext
    intro i
    rw [AlgHom.comp_apply,rename_X]
    exact congrFun he i
  have hu : ((rename e).comp f) ∘ y = y := by
    funext i
    rw [Function.comp_apply,AlgHom.comp_apply,← Function.comp_apply (f := f) (g := y),he,
      rename_X]
    rfl
  have hf : AlgebraicIndependent ℂ (f ∘ y) := by rw [he]; exact algebraicIndependent_X _ _
  have hu' := fixed h _ hu f hf (by rw [← AlgHom.comp_assoc,hfe,AlgHom.id_comp])
  refine ⟨f p,?_⟩
  rw [← aeval_rename]
  exact congrArg (aeval x) hu'

theorem polynomial_descent (hd : d < s) (hn : 0 < N) (p : Params s ℂ)
    (hp : Over (expand N ∘ elem s d) p) :
    ∃ q : Params d ℂ, aeval (expand N ∘ elem s d) q = p := by
  obtain ⟨r,rfl,hr⟩ := power_descent hd hn p hp
  obtain ⟨a,ha⟩ := esymmAlgHom_surjective ℂ (Fintype.card_fin s).le
    ⟨r,symmetric hd r hr⟩
  have he : aeval (elem s s) a = r := by
    unfold elem
    rw [← esymmAlgHom_apply,ha]
  subst r
  obtain ⟨q,hq⟩ := prefix_descent (elem s s) (elem_indep le_rfl) hd.le a hr
  refine ⟨q,?_⟩
  rw [← mapped_eval,AlgHom.comp_apply]
  exact congrArg (expand N) hq

theorem free (s d N : ℕ) (hd : d < s) (hn : 0 < N) : FreeCase s d N := by
  exact fraction_descent (expand N ∘ elem s d)
    ((elem_indep hd.le).map' (expand_injective hn)) (polynomial_descent hd hn)
    (first d (E (StandardSums.free s N))) (elem_map s d N)

theorem free_all (s d N : ℕ) (_ : 0 < d) (hd : d < s) (hn : 0 < N) :
    FreeCase s d N := free s d N hd hn

theorem regular (hd : d < s) (hn : 0 < N) :
    RegularMap (Survivors.sums d (StandardSums.free s N)) :=
  (Newton.regular_iff _ _).mpr ((free_iff hd.le hn).mpr (free s d N hd hn))

end RPH.FreeClosure
