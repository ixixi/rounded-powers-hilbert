module

public import RPH.WeightedCoefficient

@[expose] public section


/-! Positive weight for the actual projections and local charts. -/
noncomputable section
open NumberField Filter Module RPH.Laurent RPH.Projection RPH.Moving
open RPH.GenericWeights RPH.GenericJet RPH.GenericPositive RPH.GenericLinear
open RPH.GenericImage RPH.WeightedCoefficient RPH.WeightedTranslation
open Multiplicative AddMonoidAlgebra
open scoped Classical
namespace RPH.Weighted
variable {k p l c : ℕ} {K E : Type} [Field K] [NumberField K] [Field E]
    {a : ℕ → Fin k → ℝ} (f : LocalFrame a K) {S : Finset (FinitePlace K)}

def Admissible (S : Finset (FinitePlace K)) : Prop := ∀ v ∉ S, ∀ u, v.val (f.value u) = 1

theorem admissible_mono {T : Finset (FinitePlace K)} (h : Admissible f S) (hle : S ⊆ T) :
    Admissible f T := fun v hv => h v (fun x => hv (hle x))

theorem admissible_of_basis (h : ∀ v ∉ S, ∀ j, v.val (f.value (Pi.single j 1)) = 1) :
    Admissible f S := by
  intro v hv u
  have hu : ∑ j, u j • (Pi.single j 1 : Fin f.s → ℤ) = u := by
    simp_rw [← Pi.single_smul', zsmul_eq_mul, mul_one]
    funext i
    rw [Finset.sum_apply]
    exact Fintype.sum_pi_single i u
  rw [← hu,LocalFrame.value,ofAdd_sum,map_prod,show
    (↑(∏ j, f.g (ofAdd (u j • (Pi.single j 1 : Fin f.s → ℤ)))) : K) =
      ∏ j, (f.g (ofAdd (u j • (Pi.single j 1 : Fin f.s → ℤ))) : K) from
        map_prod (Units.coeHom _) _ _,map_prod]
  apply Finset.prod_eq_one
  intro j _
  rw [ofAdd_zsmul,map_zpow,Units.val_zpow_eq_zpow_val,map_zpow₀]
  change v.val (f.value (Pi.single j 1)) ^ (u j) = 1
  rw [h v hv j,one_zpow]

theorem admissible_exists : ∃ S, Admissible f S := by
  obtain ⟨S,hS⟩ := units_off_finite (x := fun i : Fin f.s => f.value (Pi.single i 1))
    (fun _ => value_ne f _)
  exact ⟨S,admissible_of_basis f hS⟩

def lambda (v : Moving.Place S) : (Fin f.s → ℤ) →+ ℝ where
  toFun u := localLog v (f.value u)
  map_zero' := by simp [LocalFrame.value,localLog]
  map_add' u w := by
    have he : f.value (u+w) = f.value u * f.value w := by
      rw [LocalFrame.value,ofAdd_add,map_mul]
      rfl
    rw [he,localLog_mul _ (value_ne f _) (value_ne f _)]

def omega (l : ℕ) (v : Moving.Place S) : Exponent f.s l →+ ℝ where
  toFun x := lambda f v (ofLex (ofLex x).1)
  map_zero' := map_zero (lambda f v)
  map_add' _ _ := map_add (lambda f v) _ _

theorem sum_lambda (hs : Admissible f S) (u : Fin f.s → ℤ) :
    ∑ v : Moving.Place S, lambda f v u = 0 :=
  product_formula (value_ne f u) (fun w hw => hs w hw u)

theorem sum_omega (hs : Admissible f S) (x : Exponent f.s l) :
    ∑ v : Moving.Place S, omega f l v x = 0 := sum_lambda f hs _

variable [Algebra K E]

def chartAt (E : Type) [Field E] [Algebra K E] (P : Split (f.W c) p l)
    (w : Moving.Place S) : ↥f.support → Fin l → E :=
  free_chart f E P (Classical.choose (represents_all f w))

theorem chartAt_eq (P : Split (f.W c) p l) {w : Moving.Place S}
    {v : RPH.Place K} (hv : absolute w = placeOf f v) :
    chartAt f E P w = free_chart f E P v := by
  have h := Classical.choose_spec (represents_all f w)
  funext e j
  simp only [chartAt,free_chart,chart_eq f (h.symm.trans hv) c (f.value e)]

theorem span_chart (hs : Admissible f S) (P : Split (f.W c) p l) :
    Submodule.span E {y | ∃ (e : ↥f.support) (v w : Moving.Place S),
      0 < lambda f v e ∧ 0 < lambda f w e ∧
      y = chartAt f E P v e - chartAt f E P w e} = ⊤ := by
  have h (e : ↥f.support) (v : RPH.Place K) (hg : grows f.incl v (f.value e)) :
      ∃ w : Moving.Place S, 0 < lambda f w e ∧ chartAt f E P w = free_chart f E P v := by
    obtain ⟨w,hw⟩ := represents_growth f (fun y hy u _ => hs y hy u) e v hg
    refine ⟨w,?_,chartAt_eq f P hw⟩
    have hh : lambda f w 0 < lambda f w (0+e.val) := growth_step f hw _ _ hg
    simpa only [map_zero,zero_add] using hh
  apply top_unique
  rw [← free_span f E P]
  apply Submodule.span_mono
  rintro y ⟨e,v,w,hv,hw,rfl⟩
  obtain ⟨v',hv',he⟩ := h e v hv
  obtain ⟨w',hw',he'⟩ := h e w hw
  exact ⟨e,v',w',hv',hw',by rw [he,he']⟩

def transform (E : Type) [Field E] [Algebra K E] (P : Split (f.W c) p l)
    (w : Moving.Place S) : RingOf E f.s l ≃ₐ[E] RingOf E f.s l :=
  translate (chartAt f E P w)

theorem common_facet (P : Split (f.W c) p l) (S : Finset (FinitePlace K)) :
    ∃ L : ℕ, 0 < L ∧ (∀ e ∈ f.support, ∀ j, |e j| ≤ (L : ℤ)) ∧
      ∀ (v : Moving.Place S) (i : Fin f.s) (b : Bool) (F : RingOf E f.s l) (B : ℤ),
        (∀ x ∈ (transform f E P v F).coeff.support, facet L i b x ≤ B) ↔
        ∀ x ∈ F.coeff.support, facet L i b x ≤ B := by
  obtain ⟨L,hL⟩ := Finite.exists_le (fun u : ↥f.support × Fin f.s => (u.1.val u.2).natAbs)
  have he (e) (he : e ∈ f.support) (j) : |e j| ≤ ((L+1 : ℕ) : ℤ) := by
    have h : (e j).natAbs ≤ L := hL (⟨e,he⟩,j)
    rw [← Int.natCast_natAbs]
    exact_mod_cast h.trans (Nat.le_succ L)
  exact ⟨L+1,by omega,he,fun v => translate_facet _ he⟩

variable (P : Split (f.W c) p l)

def theta (v : Moving.Place S) (F : RingOf E f.s l) : ℝ :=
  if h : F = 0 then 0 else
    omega f l v (Classical.choose (exists_lead (omega f l v)
      (show transform f E P v F ≠ 0 from (map_ne_zero_iff _ (transform f E P v).injective).mpr h)))

def total (S : Finset (FinitePlace K)) (F : RingOf E f.s l) : ℝ :=
  ∑ v : Moving.Place S, theta f P v F

theorem theta_leads {F : RingOf E f.s l} (hF : F ≠ 0) (v : Moving.Place S) :
    ∃ x, Leads (omega f l v) (transform f E P v F) x ∧
      theta f P v F = omega f l v x := by
  have hn := (map_ne_zero_iff _ (transform f E P v).injective).mpr hF
  refine ⟨_,Classical.choose_spec (exists_lead (omega f l v) hn),?_⟩
  rw [theta,dite_eq_right hF]

theorem theta_eq {F : RingOf E f.s l} {v : Moving.Place S} {x : Exponent f.s l}
    (hF : F ≠ 0) (hx : Leads (omega f l v) (transform f E P v F) x) :
    theta f P v F = omega f l v x := by
  obtain ⟨y,hy,he⟩ := theta_leads f P hF v
  exact he.trans (le_antisymm (hx.weight y hy.1) (hy.weight x hx.1))

theorem theta_upper {F : RingOf E f.s l} (hF : F ≠ 0) (v : Moving.Place S)
    (u : Fin f.s → ℤ) (I : Fin l → ℕ) (h : term (transform f E P v F) u I ≠ 0) :
    lambda f v u ≤ theta f P v F := by
  obtain ⟨x,hx,he⟩ := theta_leads f P hF v
  exact (hx.weight (exponent u I) (Finsupp.mem_support_iff.mpr h)).trans he.symm.le

theorem theta_mul {F G : RingOf E f.s l} (hF : F ≠ 0) (hG : G ≠ 0)
    (v : Moving.Place S) :
    theta f P v (F*G) = theta f P v F + theta f P v G := by
  obtain ⟨x,hx,he⟩ := theta_leads f P hF v
  obtain ⟨y,hy,hg⟩ := theta_leads f P hG v
  rw [he,hg,← map_add]
  apply theta_eq f P (mul_ne_zero hF hG)
  rw [map_mul]
  exact hx.mul hy

theorem total_mul {F G : RingOf E f.s l} (hF : F ≠ 0) (hG : G ≠ 0)
    (S : Finset (FinitePlace K)) :
    total f P S (F*G) = total f P S F + total f P S G := by
  simp only [total,theta_mul f P hF hG,Finset.sum_add_distrib]

theorem total_pow {F : RingOf E f.s l} (hF : F ≠ 0) (S : Finset (FinitePlace K)) (n : ℕ) :
    total f P S (F^n) = n * total f P S F := by
  have h : total f P S (1 : RingOf E f.s l) = 0 := by
    have he := total_mul f P (one_ne_zero (α := RingOf E f.s l)) one_ne_zero S
    rw [one_mul] at he
    linarith
  induction n with
  | zero => simp [h]
  | succ n ih => rw [pow_succ,total_mul f P (pow_ne_zero _ hF) hF,ih,Nat.cast_succ,add_mul,one_mul]

theorem rigid (hs : Admissible f S) {F : RingOf E f.s l} (hF : F ≠ 0) :
    0 ≤ total f P S F ∧ (total f P S F = 0 → IsUnit F) := by
  let _ : CharZero E := charZero_of_injective_ringHom (algebraMap K E).injective
  let d := fun x : Exponent f.s l => size (ofLex (ofLex x).2)
  obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image _ d
    (Finsupp.support_nonempty_iff.mpr (fun h => hF (AddMonoidAlgebra.ext h)))
  let t := ofLex (ofLex x).1
  let J := ofLex (ofLex x).2
  have hJ : term F t J ≠ 0 := Finsupp.mem_support_iff.mp hx
  have hd (u I) (hi : term F u I ≠ 0) : size I ≤ size J :=
    hmax (exponent u I) (Finsupp.mem_support_iff.mpr hi)
  apply weight_rigidity (lambda f (S := S)) (fun v => theta f P v F) f.support (chartAt f E P)
    (sum_lambda f hs) (fun u w h => character_eq f (fun v hv => hs v hv u)
      (fun v hv => hs v hv w) (fun v => (h v).le)) (span_chart f hs P) hd hJ rfl
  · intro u I he hi v
    apply theta_upper f P hF v u I
    rw [transform,highest _ _ _ _ (fun w A ha => (hd w A ha).trans he.symm.le)]
    exact hi
  · intro u I he v hn
    apply theta_upper f P hF v u I
    rw [transform,layers _ _ _ _ (fun w A ha => (hd w A ha).trans he.symm.le)]
    exact hn

theorem positive (hs : Admissible f S) {F : RingOf E f.s l} (hF : F ≠ 0)
    (h : ¬ IsUnit F) : 0 < total f P S F :=
  (rigid f P hs hF).1.lt_of_ne (fun he => h ((rigid f P hs hF).2 he.symm))

theorem zero_iff_unit (hs : Admissible f S) {F : RingOf E f.s l} (hF : F ≠ 0) :
    total f P S F = 0 ↔ IsUnit F := by
  refine ⟨(rigid f P hs hF).2,fun h => ?_⟩
  obtain ⟨G,hG⟩ := isUnit_iff_exists_inv.mp h
  have hg : G ≠ 0 := by rintro rfl; simp at hG
  have he := total_mul f P hF hg S
  rw [hG,show total f P S (1 : RingOf E f.s l) = 0 by
    simpa using total_pow f P hF S 0] at he
  linarith [(rigid f P hs hF).1,(rigid f P hs hg).1]


theorem zero_iff_single (hs : Admissible f S) {F : RingOf E f.s l} (hF : F ≠ 0) :
    total f P S F = 0 ↔ ∃ u a, a ≠ 0 ∧ F = single (exponent u 0) a := by
  rw [zero_iff_unit f P hs hF]
  constructor
  · intro h
    obtain ⟨G,hG⟩ := isUnit_iff_exists_inv.mp h
    have hg : G ≠ 0 := by rintro rfl; simp at hG
    have hb {W : Type} [AddCommMonoid W] [LinearOrder W] [IsOrderedCancelAddMonoid W]
        (w : Exponent f.s l →+ W) :
        ∀ x ∈ F.coeff.support, ∀ y ∈ G.coeff.support, w x + w y ≤ 0 := by
      apply (product_support_iff _ _ _ _).mp
      rw [hG,one_def]
      intro z hz
      rw [coeff_single,Finsupp.mem_support_iff,Finsupp.single_apply] at hz
      have hzero : 0 = z := by by_contra hn; exact hz (ite_eq_right hn)
      rw [← hzero,map_zero]
    obtain ⟨x,hx⟩ := Finsupp.support_nonempty_iff.mpr
      (show F.coeff ≠ 0 from fun e => hF (AddMonoidAlgebra.ext e))
    obtain ⟨y,hy⟩ := Finsupp.support_nonempty_iff.mpr
      (show G.coeff ≠ 0 from fun e => hg (AddMonoidAlgebra.ext e))
    let deg : Exponent f.s l →+ ℕ := {
      toFun := fun e => size (ofLex (ofLex e).2)
      map_zero' := by change size (0 : Fin l → ℕ) = 0; simp [size]
      map_add' := by
        intro i j
        change size (ofLex (ofLex i).2 + ofLex (ofLex j).2) = _
        simp only [size,Pi.add_apply,Finset.sum_add_distrib] }
    have hz (z : Exponent f.s l) (hz : z ∈ F.coeff.support) : ofLex (ofLex z).2 = 0 := by
      have hd : size (ofLex (ofLex z).2) ≤ 0 :=
        (Nat.le_add_right _ _).trans (hb deg _ hz _ hy)
      funext i
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := ofLex (ofLex z).2)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hd)
    have hu (z : Exponent f.s l) (hz : z ∈ F.coeff.support) :
        ofLex (ofLex z).1 = - ofLex (ofLex y).1 := by
      apply character_eq f (fun v hv => hs v hv _) (fun v hv => hs v hv _)
      intro v
      change lambda f v _ ≤ lambda f v (-ofLex (ofLex y).1)
      rw [map_neg]
      have h : lambda f v (ofLex (ofLex z).1) + lambda f v (ofLex (ofLex y).1) ≤ 0 :=
        hb (omega f l v) _ hz _ hy
      linarith
    have he : exponent (ofLex (ofLex x).1) 0 = x := by
      rw [← hz x hx]
      rfl
    refine ⟨ofLex (ofLex x).1,_,Finsupp.mem_support_iff.mp hx,?_⟩
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro z
    rw [he,coeff_single,Finsupp.single_apply]
    by_cases hxz : x = z
    · rw [ite_eq_left hxz,hxz]
    · rw [ite_eq_right hxz]
      by_contra hn
      have hz' := Finsupp.mem_support_iff.mpr hn
      apply hxz
      rw [← he,hu x hx,← hu z hz',← hz z hz']
      rfl
  · rintro ⟨u,a,ha,rfl⟩
    rw [isUnit_iff_exists_inv]
    refine ⟨single (exponent (-u) 0) a⁻¹,?_⟩
    rw [single_mul_single,mul_inv_cancel₀ ha,one_def]
    change single (exponent (u + -u) (0+0)) (1:E) = single 0 1
    rw [add_neg_cancel,zero_add]
    rfl

theorem deleted (hs : Admissible f S) {F : RingOf E f.s l} (hF : F ≠ 0)
    (h : ¬ IsUnit F) (n : ℕ) :
    ∃ μ : Moving.Place S → Exponent f.s l,
      (∀ v, Leads (omega f l v) (transform f E P v (F^n)) (μ v)) ∧
      (∑ v, omega f l v (μ v)) = n * total f P S F ∧
      0 < total f P S F := by
  choose μ hμ he using fun v : Moving.Place S => theta_leads f P (pow_ne_zero n hF) v
  refine ⟨μ,hμ,?_,positive f P hs hF h⟩
  rw [← total_pow f P hF S n,total]
  exact Finset.sum_congr rfl fun v _ => (he v).symm

end RPH.Weighted
