module

public import RPH.OrderedSmallFieldOpen

@[expose] public section


/-! Simultaneous descent of all the data that enter the three ordered covers. -/
noncomputable section
namespace RPH.Ordered.SmallField
open Geometric Polynomial
variable {d s N : ℕ} {S : Type} [Field S]

def equation (s N : ℕ) (ρ : ℂˣ) (prescribed : Bool) : (Params s ℂ)[X] :=
  if prescribed then fixed s ↑(ρ^N) else ordinary s

theorem equation_monic (hs : 0 < s) (N : ℕ) (ρ : ℂˣ) (a : Bool) :
    (equation s N ρ a).Monic := by
  unfold equation
  split
  · exact (Joint.shape (Nat.succ_pos s) _).1
  · exact (Joint.shape hs _).1

def imageUnit (j : Params d ℂ →+* S) (x : ℂˣ) : Sˣ :=
  Units.map (j.comp MvPolynomial.C).toMonoidHom x

def term {K : Type} [Field K] (N : ℕ) (b : Kˣ) (a : Bool) : Option K :=
  if a then some ((b : K)^N) else none

theorem equation_freeze (hd : d ≤ s) (j : Params d ℂ →+* S) (N : ℕ) (ρ : ℂˣ) (a : Bool) :
    (equation s N ρ a).map (freeze hd j) =
      family hd (j ∘ MvPolynomial.X) (term N (imageUnit j ρ) a) := by
  cases a
  · exact family_ordinary hd j
  · simp only [equation,ite_true,family_fixed,term,Units.val_pow_eq_pow_val,map_pow]
    rfl

theorem term_map {K : Type} [Field K] (u : K →+* S) (N : ℕ) (b : Kˣ) (a : Bool) :
    (term N b a).map u = term N (Units.map u.toMonoidHom b) a := by
  cases a <;> simp [term]

variable [CharZero S]

def Descent (hd : d ≤ s) (j : Params d ℂ →+* S) (p : Params s ℂ →+* ℂ)
    (σ : S →+* ℂ) (l ρ : ℂˣ) (N : ℕ) (a b : Bool) : Prop :=
  let z := j ∘ MvPolynomial.X
  let k := base z (imageUnit j l) (imageUnit j ρ) N
  let K := AlgebraicClosure k
  let P := equation s N ρ a
  k.FG ∧ ∃ (u : K →+* S) (e : K →+* ℂ) (w : Fin d → K) (v t : Kˣ),
    u.comp (algebraMap k K) = algebraMap k S ∧ e = σ.comp u ∧ Function.Injective e ∧
    u ∘ w = z ∧ Units.map u.toMonoidHom v = imageUnit j l ∧
    Units.map u.toMonoidHom t = imageUnit j ρ ∧
    u ((t : K)^N) = j (MvPolynomial.C ↑(ρ^N)) ∧ v^N = -1 ∧
    Units.map (MvPolynomial.map u).toMonoidHom (productUnit d s v t) =
      Units.map (freeze hd j).toMonoidHom (fullProduct s l ρ) ∧
    Independent e (fun i : Tail d s => p (MvPolynomial.X i.val)) ∧
    Comparison hd j u σ b P (family hd w (term N t a)) ∧
    ((family hd w (term N t a)).map (MvPolynomial.map e)).map
      (MvPolynomial.eval₂Hom (RingHom.id ℂ) (fun i : Tail d s => p (MvPolynomial.X i.val))) = P.map p

theorem descent [IsAlgClosed S] (hd : d ≤ s) (hs : 0 < s) (j : Params d ℂ →+* S)
    (hj : letI := j.toAlgebra; Algebra.IsAlgebraic (Params d ℂ) S)
    (p : Params s ℂ →+* ℂ) (hp : Function.Injective p)
    (σ : S →+* ℂ) (he : p.comp (first hd) = σ.comp j)
    {l : ℂˣ} (hl : l^N = -1) (ρ : ℂˣ) (a b : Bool)
    (hr : avoid b (equation s N ρ a) ≠ 0) : Descent hd j p σ l ρ N a b := by
  have hl' : imageUnit j l ^ N = -1 := by
    unfold imageUnit
    rw [← map_pow,hl]
    apply Units.ext
    exact (map_neg (j.comp MvPolynomial.C) 1).trans (congrArg Neg.neg (map_one _))
  obtain ⟨u,e,w,v,t,hu,rfl,hi,hw,hv,ht,hc,hv'⟩ :=
    descend (j ∘ MvPolynomial.X) (imageUnit j l) (imageUnit j ρ) hl' σ
  have hvu : Units.map u.toMonoidHom v = imageUnit j l := Units.ext hv
  have htu : Units.map u.toMonoidHom t = imageUnit j ρ := Units.ext ht
  have hm : (family hd w (term N t a)).map (MvPolynomial.map u) =
      (equation s N ρ a).map (freeze hd j) := by
    rw [family_map,term_map,htu,hw,equation_freeze]
  have h := compare_open hd j hj p hp σ he u b (equation_monic hs N ρ a)
    (family_monic hd hs w _) hr hm
  refine ⟨base_fg _ _ _ _,u,σ.comp u,w,v,t,hu,rfl,hi,hw,hvu,htu,?_,hv',?_,
    independent hd j hj p hp σ he u,h,?_⟩
  · rw [hc,Units.val_pow_eq_pow_val,map_pow,map_pow]
    rfl
  · rw [productUnit_map,hvu,htu,productUnit_freeze]
    rfl
  · rw [h.2.1]
    exact agrees_at_point hd j hj p hp σ he _

end RPH.Ordered.SmallField
