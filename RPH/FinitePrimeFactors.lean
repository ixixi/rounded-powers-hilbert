module

public import RPH.FinitePrimePolynomial
public import RPH.FinitePrimeTable

@[expose] public section


/-! A monic quintic without a linear factor has just two possible
factorization types. The two tests in the table characterize them,
including the failures at every earlier prime. -/
open Polynomial RPH.FinitePrimeKernel RPH.FinitePrimePolynomial
open RPH.FinitePrimeSound RPH.FinitePrimeTests RPH.FinitePrimeTable
noncomputable section
namespace RPH.FinitePrimeFactors
variable {K : Type} [Field K] {f g : K[X]}

def NoLinear (f : K[X]) : Prop := ∀ z, ¬ f.IsRoot z

def TwoThree {R : Type} [CommRing R] (f : R[X]) : Prop :=
  ∃ a b : R[X], f = a*b ∧ a.Monic ∧ b.Monic ∧
    a.natDegree = 2 ∧ b.natDegree = 3 ∧ Irreducible a ∧ Irreducible b

theorem noLinear_of_dvd (hf : NoLinear f) (h : g ∣ f) : NoLinear g :=
  fun z hz => hf z (hz.dvd h)

theorem noLinear_irr (hf : Irreducible f) (hd : 1 < f.natDegree) : NoLinear f := by
  intro z hz
  have he := (hf.dvd_iff.mp (dvd_iff_isRoot.mpr hz)).resolve_left
    (irreducible_X_sub_C z).not_isUnit
  have h := natDegree_le_of_dvd he.dvd (X_sub_C_ne_zero z)
  rw [natDegree_X_sub_C] at h
  omega

theorem noLinear_23 (hf : TwoThree f) : NoLinear f := by
  obtain ⟨a,b,rfl,_,_,ha,hb,ia,ib⟩ := hf
  intro z hz
  rw [IsRoot,eval_mul,mul_eq_zero] at hz
  exact hz.elim (noLinear_irr ia (by omega) z) (noLinear_irr ib (by omega) z)

theorem noLinear_deg_one (hf : NoLinear f) (hg : g.Monic) (hd : g.natDegree = 1) :
    ¬ g ∣ f := by
  rw [hg.eq_X_add_C hd,← sub_neg_eq_add,← map_neg, dvd_iff_isRoot]
  exact hf _

theorem small_irr (hf : f.Monic) (hn : NoLinear f)
    (hd : 1 < f.natDegree ∧ f.natDegree ≤ 3) : Irreducible f := by
  have h1 : f ≠ 1 := by rintro rfl; simp at hd
  apply (hf.irreducible_iff_lt_natDegree_lt h1).mpr
  intro g hg hdg
  rw [Finset.mem_Ioc] at hdg
  exact noLinear_deg_one hn hg (by omega)

theorem classify (hf : f.Monic) (hd : f.natDegree = 5) (hn : NoLinear f) :
    Irreducible f ∨ TwoThree f := by
  by_cases hi : Irreducible f
  · exact .inl hi
  have h1 : f ≠ 1 := by rintro rfl; simp at hd
  rw [hf.irreducible_iff_lt_natDegree_lt h1] at hi
  push Not at hi
  obtain ⟨a,ha,hdeg,had⟩ := hi
  rw [Finset.mem_Ioc] at hdeg
  have hna : a.natDegree = 2 := by
    have hne : a.natDegree ≠ 1 := fun e => noLinear_deg_one hn ha e had
    omega
  obtain ⟨b,hb⟩ := had
  have hm := ha.of_mul_monic_left (hb ▸ hf)
  have hnb : b.natDegree = 3 := by
    rw [hb,natDegree_mul ha.ne_zero hm.ne_zero,hna] at hd
    omega
  refine .inr ⟨a,b,hb,ha,hm,hna,hnb,?_,?_⟩
  · exact small_irr ha (noLinear_of_dvd hn ⟨b,hb⟩) (by omega)
  · exact small_irr hm (noLinear_of_dvd hn ⟨a,hb.trans (mul_comm _ _)⟩) (by omega)

variable {p : ℕ} [Fact (Nat.Prime p)]
theorem frob_iff {f : (ZMod p)[X]} (hf : Irreducible f) (n : ℕ) :
    f ∣ X^(p^n)-X ↔ f.natDegree ∣ n := by
  simpa only [Nat.card_zmod] using
    (hf.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n:=n)).symm

theorem factors_coprime (ha : Irreducible f) (hb : Irreducible g)
    (hda : f.natDegree = 2) (hdb : g.natDegree = 3) : IsCoprime f g := by
  apply ha.coprime_iff_not_dvd.mpr
  intro hd
  have h := natDegree_le_of_dvd ((ha.dvd_irreducible_iff_associated hb).mp hd).symm.dvd ha.ne_zero
  omega

theorem frob_23 {f : (ZMod p)[X]} (hf : TwoThree f) (n : ℕ) :
    f ∣ X^(p^n)-X ↔ 2 ∣ n ∧ 3 ∣ n := by
  obtain ⟨a,b,rfl,_,_,ha,hb,ia,ib⟩ := hf
  rw [← ha,← hb,← frob_iff ia,← frob_iff ib]
  exact ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,
    fun h => (factors_coprime ia ib ha hb).mul_dvd h.1 h.2⟩

omit [Fact (Nat.Prime p)] in
theorem skip_all (v : V) (h : ∀ t, t < p → linear p v t = false) :
    (Nat.rec true (fun t a => !linear p v t && a) p) = true := by
  suffices ∀ k ≤ p, (Nat.rec true (fun t a => !linear p v t && a) k) = true from this _ le_rfl
  intro k
  induction k with
  | zero => intro; rfl
  | succ k ih =>
    intro hk
    change (!linear p v k && Nat.rec true (fun t a => !linear p v t && a) k) = true
    rw [h k hk,ih (Nat.le_of_succ_le hk)]
    rfl

theorem check_iff (v : V) (hc : p < 300) (n : ℕ) :
    witness v p n = true ↔ NoLinear (poly (ZMod p) v) ∧
      poly (ZMod p) v ∣ X^(p^n)-X := by
  simp only [witness,Bool.and_eq_true,← divides_iff v hc n]
  constructor
  · intro hw
    refine ⟨?_,hw.2⟩
    intro z hz
    rw [IsRoot,poly_eval,← val_res _ z p] at hz
    exact no_fixed (all_linear _ _ hw.1) hz (ZMod.pow_card _)
  · rintro ⟨hn,hd⟩
    refine ⟨skip_all _ ?_,hd⟩
    intro t _
    by_contra! ht
    have ht' : linear p (v.res p) t = true := Bool.eq_true_of_not_eq_false ht
    rw [linear,beq_iff_eq,← Nat.dvd_iff_mod_eq_zero,← CharP.cast_eq_zero_iff (ZMod p) p] at ht'
    push_cast at ht'
    apply hn (t : ZMod p)
    rw [IsRoot,poly_eval,← val_res _ _ p,← ht']
    simp only [val]
    ring

theorem five (v : V) (hc : p < 300) :
    witness v p 5 = true ↔ Irreducible (poly (ZMod p) v) := by
  rw [check_iff v hc]
  constructor
  · rintro ⟨hn,hd⟩
    rcases classify (poly_monic _ _) (poly_degree _ _) hn with h | h
    · exact h
    · rw [frob_23 h] at hd
      omega
  · intro hi
    rw [frob_iff hi,poly_degree]
    exact ⟨noLinear_irr hi (by rw [poly_degree];decide),dvd_rfl⟩

theorem six (v : V) (hc : p < 300) :
    witness v p 6 = true ↔ TwoThree (poly (ZMod p) v) := by
  rw [check_iff v hc]
  constructor
  · rintro ⟨hn,hd⟩
    rcases classify (poly_monic _ _) (poly_degree _ _) hn with h | h
    · rw [frob_iff h,poly_degree] at hd
      omega
    · exact h
  · intro h
    rw [frob_23 h]
    exact ⟨noLinear_23 h,by decide⟩

theorem gcd_zero [DecidableEq K] (h : IsCoprime f g) : (gcd f g).natDegree = 0 :=
  natDegree_eq_zero_of_isUnit (h.isUnit_of_dvd' (gcd_dvd_left _ _) (gcd_dvd_right _ _))

theorem gcd_one_iff {f : (ZMod p)[X]} (hf : f.Monic) (hd : f.natDegree = 5) :
    (gcd f (X^p-X)).natDegree = 0 ↔ NoLinear f := by
  have h (g : (ZMod p)[X]) (hi : Irreducible g) (hdg : 1 < g.natDegree) :
      IsCoprime g (X^p-X) := by
    apply hi.coprime_iff_not_dvd.mpr
    simpa only [pow_one] using (mt (frob_iff hi 1).mp
      (fun hdiv => (Nat.not_le_of_lt hdg) (Nat.le_of_dvd (by decide) hdiv)))
  constructor
  · intro hgc z hz
    have hdv : X-C z ∣ X^p-X := dvd_iff_isRoot.mpr (by simp [IsRoot,ZMod.pow_card])
    have hne : gcd f (X^p-X) ≠ 0 := by
      intro hzero
      have hh := gcd_dvd_left f (X^p-X)
      rw [hzero,zero_dvd_iff] at hh
      exact hf.ne_zero hh
    have hh := natDegree_le_of_dvd (dvd_gcd (dvd_iff_isRoot.mpr hz) hdv) hne
    rw [hgc,natDegree_X_sub_C] at hh
    omega
  · intro hn
    rcases classify hf hd hn with hi|⟨a,b,rfl,_,_,ha,hb,ia,ib⟩
    · exact gcd_zero (h _ hi (by omega))
    · exact gcd_zero ((h a ia (by omega)).mul_left (h b ib (by omega)))

theorem gcd_two_irr {f : (ZMod p)[X]} (hd : f.natDegree = 5) (hi : Irreducible f) :
    (gcd f (X^(p^2)-X)).natDegree = 0 := by
  apply gcd_zero
  rw [hi.coprime_iff_not_dvd,frob_iff hi,hd]
  decide

theorem gcd_two_23 {f : (ZMod p)[X]} (ht : TwoThree f) :
    (gcd f (X^(p^2)-X)).natDegree = 2 := by
  obtain ⟨a,b,rfl,ma,mb,ha,hb,ia,ib⟩ := ht
  let g : (ZMod p)[X] := X^(p^2)-X
  have had : a ∣ g := (frob_iff ia _).mpr (by rw [ha])
  have hbc : IsCoprime b g :=
    ib.coprime_iff_not_dvd.mpr (by rw [frob_iff ib,hb]; decide)
  have hgc : IsCoprime (gcd (a*b) g) b :=
    hbc.symm.of_isCoprime_of_dvd_left (gcd_dvd_right _ _)
  have hd₁ := hgc.dvd_of_dvd_mul_right (gcd_dvd_left (a*b) g)
  have hd₂ : a ∣ gcd (a*b) g := dvd_gcd (dvd_mul_right _ _) had
  have hne : gcd (a*b) g ≠ 0 := by
    intro hzero
    rw [hzero,zero_dvd_iff] at hd₁
    exact ma.ne_zero hd₁
  exact (le_antisymm (natDegree_le_of_dvd hd₁ ma.ne_zero)
    (natDegree_le_of_dvd hd₂ hne)).trans ha

theorem gcd_tests {f : (ZMod p)[X]} (hf : f.Monic) (hd : f.natDegree = 5)
    (h : (gcd f (X^p-X)).natDegree = 0) :
    ((gcd f (X^(p^2)-X)).natDegree = 0 ↔ Irreducible f) ∧
    ((gcd f (X^(p^2)-X)).natDegree = 2 ↔ TwoThree f) := by
  have cases := classify hf hd ((gcd_one_iff hf hd).mp h)
  refine ⟨⟨?_,gcd_two_irr hd⟩,⟨?_,gcd_two_23⟩⟩
  · intro he
    exact cases.resolve_right (fun ht => by rw [gcd_two_23 ht] at he; contradiction)
  · intro he
    exact cases.resolve_left (fun hi => by rw [gcd_two_irr hd hi] at he; contradiction)

/-- Least in the entire set of primes of the prescribed factorization type. -/
theorem least {m : ℕ} (hl : 1 ≤ m) (hu : m ≤ 10000) :
    ∃ p q, Record m p q ∧ p ≠ q ∧
      IsLeast {r : ℕ | r.Prime ∧ Irreducible (poly (ZMod r) (coeffs m))} p ∧
      IsLeast {r : ℕ | r.Prime ∧ TwoThree (poly (ZMod r) (coeffs m))} q := by
  obtain ⟨p,q,hp,hq,rec⟩ := certificates hl hu
  obtain ⟨pp,wp,fp,ep⟩ := first hp
  obtain ⟨pq,wq,fq,eq⟩ := first hq
  let : Fact p.Prime := ⟨pp⟩
  let : Fact q.Prime := ⟨pq⟩
  have hi := (five _ fp).mp wp
  have ht := (six _ fq).mp wq
  refine ⟨p,q,rec,?_,⟨⟨pp,hi⟩,?_⟩,⟨⟨pq,ht⟩,?_⟩⟩
  · rintro rfl
    have hz := gcd_two_irr (poly_degree _ _) hi
    rw [gcd_two_23 ht] at hz
    contradiction
  · rintro r ⟨pr,hr⟩
    let : Fact r.Prime := ⟨pr⟩
    by_contra! h
    have hw := (five _ (h.trans fp)).mpr hr
    rw [ep r h pr] at hw
    contradiction
  · rintro r ⟨pr,hr⟩
    let : Fact r.Prime := ⟨pr⟩
    by_contra! h
    have hw := (six _ (h.trans fq)).mpr hr
    rw [eq r h pr] at hw
    contradiction

end RPH.FinitePrimeFactors
