module

public import RPH.SimplePrimePrincipal
public import Mathlib.Tactic.Ring

@[expose] public section


/-! A height-one Jacobian test for reduced inverse images in a factorial domain. -/
noncomputable section
open scoped Classical
open MvPolynomial Finset
namespace RPH.SimplePrime

variable {ι E R α : Type} [Field E] [CommRing R] [Fintype ι]
  (θ : MvPolynomial ι E →+* R)

/-- Independence of the differential rows, both generically and modulo each prime. -/
structure Test (D : α → R →+ R) : Prop where
  const : ∀ i (a : E), D i (θ (C a)) = 0
  product : ∀ i x y, D i (x * y) = D i x * y + x * D i y
  detect : ∀ {q : R}, q = 0 ∨ Prime q → ∀ b : ι → R,
    (∀ i, q ∣ ∑ j, b j * D i (θ (X j))) → ∀ j, q ∣ b j

variable {θ} {D : α → R →+ R} (h : Test θ D)
include h

theorem Test.chain (i : α) (F : MvPolynomial ι E) :
    D i (θ F) = ∑ j, θ (pderiv j F) * D i (θ (X j)) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [h.const]
  | add x y hx hy => simp only [map_add,hx,hy,add_mul,sum_add_distrib]
  | mul_X x k hx =>
    rw [map_mul,h.product,hx,sum_mul]
    simp only [pderiv_mul,map_add,map_mul,add_mul,sum_add_distrib,pderiv_X,Pi.single_apply]
    simp [mul_comm,mul_left_comm]

variable [CharZero E] [IsDomain R]

theorem Test.nonzero {G : MvPolynomial ι E} (hG : G ≠ 0) : θ G ≠ 0 := by
  intro hz
  obtain ⟨F,hF,j,hj⟩ := minimal_partial (fun F => θ F = 0)
    (fun a ha => (map_eq_zero_iff (θ.comp C) (θ.comp C).injective).mp ha) ⟨G,hG,hz⟩
  apply hj
  exact zero_dvd_iff.mp (h.detect (Or.inl rfl) (fun r => θ (pderiv r F))
    (fun i => by rw [← h.chain,hF,map_zero]) j)

omit [CharZero E] [IsDomain R] in
theorem Test.critical {q : R} (hq : Prime q) {F : MvPolynomial ι E}
    (hF : q * q ∣ θ F) (j : ι) : q ∣ θ (pderiv j F) := by
  obtain ⟨a,ha⟩ := hF
  apply h.detect (Or.inr hq) (fun r => θ (pderiv r F)) _ j
  intro i
  rw [← h.chain,ha,h.product,h.product]
  exact ⟨D i q * a + D i q * a + q * D i a,by ring⟩

omit [CharZero E] [IsDomain R] in
/-- The derivative vectors of two relations are proportional on the divisor. -/
theorem Test.wedge {q : R} (hq : Prime q) {F G : MvPolynomial ι E} {a b : R}
    (hF : θ F = q * a) (hG : θ G = q * b) (j : ι) :
    q ∣ θ (pderiv j F) * b - θ (pderiv j G) * a := by
  apply h.detect (Or.inr hq) (fun r => θ (pderiv r F) * b - θ (pderiv r G) * a) _ j
  intro i
  simp only [sub_mul,mul_right_comm _ b (D i _),mul_right_comm _ a (D i _),sum_sub_distrib,
    ← sum_mul,← h.chain,hF,hG,h.product]
  exact ⟨D i a * b - D i b * a,by ring⟩

omit [IsDomain R] in
theorem Test.no_square {q : R} (hq : Prime q) {G : MvPolynomial ι E}
    (hG : Squarefree G) : ¬ q * q ∣ θ G := by
  intro h2
  let I := (Ideal.span {q}).comap θ
  have hq' := (Ideal.span_singleton_prime hq.ne_zero).mpr hq
  have : I.IsPrime := Ideal.comap_isPrime θ _
  have mem (F) : F ∈ I ↔ q ∣ θ F := Ideal.mem_span_singleton
  have hc (x : E) (hx : C x ∈ I) : x = 0 := by
    by_contra hn
    exact hq.not_dvd_one (((mem _).mp hx).trans
      (((isUnit_iff_ne_zero.mpr hn).map (θ.comp C)).dvd))
  have hg := (mem G).mpr ((dvd_mul_right q q).trans h2)
  obtain ⟨F,hF,j,hj⟩ := minimal_partial (fun F => F ∈ I) hc ⟨G,hG.ne_zero,hg⟩
  obtain ⟨a,ha⟩ := (mem _).mp hF
  have hf : ¬q ∣ θ (pderiv j F) := fun hd => hj ((mem _).mpr hd)
  have sep (T) (ht : T ∈ I) (hz : pderiv j T = 0) : T = 0 := by
    by_contra ht'
    obtain ⟨U,⟨hu,hu'⟩,i,hi⟩ := minimal_partial (fun U => U ∈ I ∧ pderiv j U = 0)
      (fun x hx => hc x hx.1) ⟨T,ht',ht,hz⟩
    obtain ⟨b,hb⟩ := (mem _).mp hu
    have hw := h.wedge hq ha hb j
    rw [hu',map_zero,zero_mul,sub_zero] at hw
    have hd := (hq.dvd_or_dvd hw).resolve_left hf
    apply hi
    refine ⟨(mem _).mpr (h.critical hq ?_ i),?_⟩
    · rw [hb]; exact mul_dvd_mul_left _ hd
    · rw [pderiv_comm,hu',map_zero]
  have ne : I ≠ ⊥ := fun e => hG.ne_zero (Ideal.mem_bot.mp (e ▸ hg))
  obtain ⟨p,hp⟩ := (Submodule.isPrincipal_iff I).mp (principal I ne j sep)
  have iff (T) : T ∈ I ↔ p ∣ T := by rw [hp]; exact Ideal.mem_span_singleton
  have hd := (mem p).mp ((iff _).mpr (dvd_refl _))
  have hp' : ¬ q ∣ θ (pderiv j p) := by
    intro h'
    obtain ⟨T,e⟩ := (iff _).mp hF
    apply hf
    rw [e,pderiv_mul,map_add,map_mul,map_mul]
    exact dvd_add (dvd_mul_of_dvd_left h' _) (dvd_mul_of_dvd_left hd _)
  obtain ⟨T,e⟩ := (iff _).mp hg
  have hd' := h.critical hq h2 j
  rw [e,pderiv_mul,map_add,map_mul,map_mul] at hd'
  have ht : q ∣ θ T := (hq.dvd_or_dvd
    ((dvd_add_left (dvd_mul_of_dvd_left hd _)).mp hd')).resolve_left hp'
  have hu := hG (x := p) (by rw [e]; exact mul_dvd_mul_left _ ((iff _).mp ((mem _).mpr ht)))
  exact hq.not_dvd_one (hd.trans (hu.map θ).dvd)

theorem Test.squarefree [UniqueFactorizationMonoid R] {G : MvPolynomial ι E}
    (hG : Squarefree G) : Squarefree (θ G) := by
  intro x hx
  by_contra hn
  have h0 : x ≠ 0 := by
    rintro rfl
    rw [zero_mul,zero_dvd_iff] at hx
    exact h.nonzero hG.ne_zero hx
  obtain ⟨q,hq,hd⟩ := WfDvdMonoid.exists_irreducible_factor hn h0
  exact h.no_square hq.prime hG ((mul_dvd_mul hd hd).trans hx)

end RPH.SimplePrime
