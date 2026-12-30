module

public import RPH.Series
public import RPH.ConstantFields

@[expose] public section


/-! A substitution on coefficients that preserves all formal variables. -/
noncomputable section
open Filter RPH.Parameters MvPolynomial
open scoped Classical
namespace RPH.Series
variable {k : ℕ} {K E L : Type} [Field K] [Field E] [Field L]

def mv (k : ℕ) (φ : E →+* Sequences K) : Params k E →+* Sequences (Params k K) :=
  eval₂Hom ((point C).comp φ) fun i => fixed (Params k K) (X i)

theorem mv_C (φ : E →+* Sequences K) (x : E) :
    mv k φ (C x) = point C (φ x) := by simp [mv]

theorem mv_X (φ : E →+* Sequences K) (i : Fin k) :
    mv k φ (X i) = fixed (Params k K) (X i) := by simp [mv]

theorem mv_coeff (φ : E →+* Sequences K) (p : Params k E) (m : Fin k →₀ ℕ) :
    Germ.map (fun f : Params k K => f.coeff m) (mv k φ p) = φ (p.coeff m) := by
  induction p using MvPolynomial.induction_on generalizing m with
  | C a =>
    rw [mv_C,coeff_C,apply_ite φ,map_zero]
    generalize φ a = x
    induction x using Germ.inductionOn with
    | h b =>
      split
      · rename_i e
        exact Germ.coe_eq.mpr (Eventually.of_forall fun n => by
          change ((C (b n) : Params k K).coeff m) = b n
          simp [e])
      · rename_i e
        exact Germ.coe_eq.mpr (Eventually.of_forall fun n => by
          change ((C (b n) : Params k K).coeff m) = 0
          simp [e])
  | add p q hp hq =>
    rw [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,map_add,← hp,← hq]
    exact Germ.inductionOn₂ (mv k φ p) (mv k φ q) fun a b => rfl
  | mul_X p i hp =>
    rw [map_mul,mv_X,coeff_mul_X',apply_ite φ,map_zero,← hp]
    generalize mv k φ p = x
    induction x using Germ.inductionOn with
    | h b =>
      split
      · rename_i e
        exact Germ.coe_eq.mpr (Eventually.of_forall fun n => by
          change ((b n * X i).coeff m) = _
          rw [coeff_mul_X',ite_eq_left e]
          rfl)
      · rename_i e
        exact Germ.coe_eq.mpr (Eventually.of_forall fun n => by
          change ((b n * X i).coeff m) = 0
          rw [coeff_mul_X',ite_eq_right e])

theorem mv_nonzero (φ : E →+* Sequences K) {p : Params k E} {q : ℕ → Params k K}
    (h : mv k φ p = ↑q) (hp : p ≠ 0) : ∀ᶠ n in atTop, q n ≠ 0 := by
  obtain ⟨m,hm⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hp)
  have hu := (isUnit_iff_ne_zero.mpr (mem_support_iff.mp hm)).map φ
  rw [← mv_coeff, h, Germ.map_coe] at hu
  filter_upwards [GenericGerms.unit_nonzero hu] with n hn
  exact fun hq => hn (by simp [hq])

def mv_field (k : ℕ) (φ : E →+* Sequences K) :
    Params k E →+* Sequences (Functions k K) :=
  (point (algebraMap _ _)).comp (mv k φ)

theorem mv_regular (φ : E →+* Sequences K) (p : ↥(nonZeroDivisors (Params k E))) :
    IsUnit (mv_field k φ p.val) := by
  obtain ⟨q,hq⟩ : ∃ q : ℕ → Params k K, mv k φ p.val = ↑q :=
    Germ.inductionOn (mv k φ p.val) fun q => ⟨q,rfl⟩
  have hv := mv_nonzero φ hq (nonZeroDivisors.ne_zero p.property)
  rw [mv_field,RingHom.comp_apply,hq]
  apply GenericGerms.unit_of_nonzero (x := fun n => algebraMap (Params k K) (Functions k K) (q n))
  exact hv.mono fun n hn => fun e => hn ((IsFractionRing.injective _ _)
    (e.trans (map_zero _).symm))

def fresh (k : ℕ) (φ : E →+* Sequences K) : Functions k E →+* Sequences (Functions k K) :=
  IsLocalization.lift (mv_regular φ)

theorem fresh_pol (φ : E →+* Sequences K) (p : Params k E) :
    fresh k φ (Constants.pol p) = mv_field k φ p := IsLocalization.lift_eq _ _

theorem fresh_change (φ : L →+* Sequences K) (ι : E →+* L) (p : Functions k E) :
    fresh k φ (Constants.changeField k ι p) = fresh k (φ.comp ι) p := by
  have h (q : Params k E) : mv k φ (MvPolynomial.map ι q) = mv k (φ.comp ι) q := by
    induction q using MvPolynomial.induction_on with
    | C a => rw [map_C,mv_C,mv_C];rfl
    | add _ _ ha hb => rw [map_add,map_add,map_add,ha,hb]
    | mul_X _ i hp => rw [map_mul,map_mul,map_mul,hp,map_X,mv_X,mv_X]
  have he : (fresh k φ).comp (Constants.changeField k ι) = fresh k (φ.comp ι) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Params k E))
    apply RingHom.ext
    intro b
    change fresh k φ (Constants.changeField k ι (Constants.pol b)) =
      fresh k (φ.comp ι) (Constants.pol b)
    rw [Constants.change_pol,fresh_pol,fresh_pol,mv_field,mv_field,RingHom.comp_apply,
      RingHom.comp_apply,h]
  exact DFunLike.congr_fun he p

end RPH.Series
