module

public import RPH.GroupIntegral
public import RPH.GroupPaths

@[expose] public section


/-! The integral model of a shifted monic polynomial, including
the identification of every specialized root with its actual sheet. -/
noncomputable section
open Polynomial Equiv RPH.Ordering RPH.RationalCover
open scoped Classical
namespace RPH.GroupComparison
variable {f : ℂ[X]} {c b u : ℂ} {V : Finset ℂ} {d : ℕ}

def pencil (f : ℂ[X]) (c b u : ℂ) : ℂ[X][X] :=
  f.map C + C (C c * X + C b + C u)

theorem pencil_monic (hd : 2 ≤ d) (v : Fin (d-1) → ℂ) (c b u : ℂ) :
    (pencil (Critical.form d v) c b u).Monic := by
  have hm : (Critical.form d v).Monic :=
    monic_X_pow_add (degree_lt_degree (Critical.tail_small hd v |>.trans_eq
      (natDegree_X_pow (R := ℂ) (n := d)).symm) |>.trans_eq (degree_X_pow d))
  refine (hm.map _).add_of_left (degree_C_le.trans_lt ?_)
  rw [degree_eq_natDegree (hm.map _).ne_zero,hm.natDegree_map,Critical.form_degree hd]
  exact_mod_cast (show 0 < d by omega)

theorem pencil_specialize (f : ℂ[X]) (c b u t : ℂ) :
    (pencil f c b u).map (evalRingHom t) = -(shifted f b u - C t * C c) := by
  have h : (evalRingHom t).comp C = RingHom.id ℂ := RingHom.ext fun _ => eval_C
  rw [pencil,Polynomial.map_add,Polynomial.map_map,h,Polynomial.map_id,map_C,
    shifted_equation,neg_neg]
  simp

theorem pencil_generic (f : ℂ[X]) (a b u : ℤ) :
    genericLine (pencil f a b u) =
      f.map RatFunc.C + C ((a : T) * RatFunc.X + (b : T) + (u : T)) := by
  rw [genericLine,pencil,Polynomial.map_add,Polynomial.map_map,map_C]
  have he : (algebraMap ℂ[X] T).comp C = RatFunc.C := RingHom.ext RatFunc.algebraMap_C
  rw [he]
  simp only [map_add,map_mul,RatFunc.algebraMap_X,map_intCast]

theorem pencil_sep (h : Regular (shifted f b u) (C c) V d) (t : Base V) :
    ((pencil f c b u).map (evalRingHom t.val)).Separable := by
  have hs := h.separable t
  rw [pencil_specialize,separable_def,derivative_neg]
  exact IsCoprime.neg_right (IsCoprime.neg_left hs)

theorem pencil_labels (h : Regular (shifted f b u) (C c) V d)
    (hm : (pencil f c b u).Monic) {t : Base V} {φ : A →+* ℂ}
    (hφ : φ.comp (algebraMap ℂ[X] A) = evalRingHom t.val) :
    ∃ e : RootSpace (genericLine (pencil f c b u)) ≃ Fiber (shifted f b u) (C c) V t,
      ∀ x, (e x).val.val = φ (integralRoot hm x) := by
  obtain ⟨g,hg⟩ := specialized_equiv hφ hm (pencil_sep h t)
  have he : ((pencil f c b u).map (evalRingHom t.val)).rootSet ℂ =
    (shifted f b u - C t.val * C c).rootSet ℂ := by rw [pencil_specialize,rootSet_neg]
  let w := Equiv.subtypeEquivRight (Set.ext_iff.mp he)
  exact ⟨(g.trans w).trans (h.rootEquiv t).symm,hg⟩

end RPH.GroupComparison
