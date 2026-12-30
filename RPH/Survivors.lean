module

public import RPH.RankLink

@[expose] public section


/-! The coordinate quotient selecting precisely the surviving powers. -/
noncomputable section
open scoped Classical
open Finset Polynomial
namespace RPH.Survivors

variable {k s h u c : ℕ} {K : Type} [Field K]

def index (k : ℕ) (hu : 0 < u) (i : Fin (k/u)) : Fin k :=
  ⟨(i.val+1)*u - 1, by
    have h₁ : 0 < (i.val+1)*u := Nat.mul_pos (Nat.succ_pos i.val) hu
    have h₂ : (i.val+1)*u ≤ k := (Nat.le_div_iff_mul_le hu).mp i.isLt
    omega⟩

theorem index_eq (hu : 0 < u) (i : Fin (k/u)) :
    (index k hu i).val + 1 = (i.val+1)*u :=
  Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) hu)

theorem index_inj (k : ℕ) (hu : 0 < u) : Function.Injective (index k hu) := by
  intro i j hij
  apply Fin.ext
  apply Nat.succ.inj
  apply Nat.eq_of_mul_eq_mul_right hu
  rw [← index_eq hu i, ← index_eq hu j, hij]

theorem index_mem (hu : 0 < u) (j : Fin k) :
    j ∈ Set.range (index k hu) ↔ u ∣ j.val+1 := by
  constructor
  · rintro ⟨i, rfl⟩
    rw [index_eq]
    exact dvd_mul_left _ _
  · intro hd
    have h₀ : 0 < (j.val+1)/u := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hd) hu
    let i : Fin (k/u) := ⟨(j.val+1)/u - 1, by
      have hle : (j.val+1)/u ≤ k/u := Nat.div_le_div_right j.isLt
      omega⟩
    refine ⟨i, Fin.ext (Nat.succ.inj ?_)⟩
    change (index k hu i).val + 1 = j.val+1
    rw [index_eq]
    change ((j.val + 1) / u - 1 + 1) * u = _
    rw [Nat.sub_add_cancel h₀, Nat.div_mul_cancel hd]

def pick (k : ℕ) (hu : 0 < u) : (Fin k → K) →ₗ[K] (Fin (k/u) → K) :=
  LinearMap.pi fun i => LinearMap.proj (index k hu i)

theorem pick_surj (k : ℕ) (hu : 0 < u) : Function.Surjective (pick (K := K) k hu) := by
  exact (index_inj k hu).surjective_comp_right

variable [NumberField K] {X : ℝ} (f : Frame (consecutive X k) K)

theorem pick_kernel {x : K} (hx : 1 < ‖f.incl x‖)
    (he : f.incl x = X) (hi : IsIntegral ℤ x)
    (hh : h = Rank.collapse f.incl x) (hm : h ∣ f.M)
    (hu : 0 < u) (hu' : u = h / h.gcd c) :
    LinearMap.ker (pick (K := K) k hu) = f.W c := by
  have hpos : 0 < h := Nat.pos_of_dvd_of_pos hm f.pos
  ext z
  rw [LinearMap.mem_ker, Frame.W, f.bases x he,
    Rank.differences_iff _ hx hi f.pos (hh ▸ hm), ← hh]
  constructor
  · intro hz j hj
    rw [Rank.survives hpos, ← hu', ← index_mem hu] at hj
    obtain ⟨i, rfl⟩ := hj
    exact congrFun hz i
  · intro hz
    funext i
    exact hz _ ((Rank.survives hpos _ _).mpr (by rw [← hu', index_eq]; exact dvd_mul_left _ _))


def character (N : ℕ) (v : Fin s → ℤ) : Functions s ℂ :=
  ∏ j, (algebraMap (Params s ℂ) (Functions s ℂ) (MvPolynomial.X j) ^ N) ^ v j

theorem character_nsmul (N n : ℕ) (v : Fin s → ℤ) :
    character N (n • v) = character N v ^ n := by
  rw [character,character,← prod_pow]
  refine prod_congr rfl (fun j _ => ?_)
  rw [Pi.smul_apply,nsmul_eq_mul,mul_comm,zpow_mul,zpow_natCast]

def sums {ι : Type} [Fintype ι] (d : ℕ) (x : ι → Functions s ℂ) (i : Fin d) :
    Functions s ℂ := ∑ γ, x γ ^ (i.val+1)

section Sums
variable {p : ℚ[X]} {x : K} {q r : ℕ} (w : p.rootSet K → Fin f.s → ℤ)

def scaled (r u N : ℕ) (γ : p.rootSet K) : Functions f.s ℂ :=
  algebraMap ℂ (Functions f.s ℂ) (f.incl (γ.val ^ r)) * character N (u • w γ)

theorem character_value (he : f.incl x = X) (hm : f.M = h*q)
    (hw : ∀ γ, f.value (w γ) = γ.val ^ q)
    {γ : p.rootSet K} {σ : K ≃ₐ[ℚ] K} (hσ : γ.val = σ (x ^ h))
    (j : Fin k) :
    f.value ((j.val+1) • w γ) = σ (f.b j ^ f.M) := by
  rw [f.value_pow,hw,f.bases x he,hm,hσ,← map_pow,← map_pow,← pow_mul,
    ← pow_mul,← pow_mul,← mul_assoc,mul_comm (h*q)]

theorem character_projection (hx : 1 < ‖f.incl x‖) (he : f.incl x = X)
    (hm : f.M = h*q) (hr : u*c = h*r) (hu : 0 < u)
    (hker : LinearMap.ker (pick (K := K) k hu) = f.W c)
    (hw : ∀ γ, f.value (w γ) = γ.val ^ q)
    {γ : p.rootSet K} {σ : K ≃ₐ[ℚ] K} (hσ : γ.val = σ (x ^ h))
    (i : Fin (k/u)) :
    f.projected (pick k hu) c (((index k hu i).val+1) • w γ) i =
      (γ.val ^ r) ^ (i.val+1) := by
  have hv := character_value f w he hm hw hσ (index k hu i)
  have hg : grows f.incl (.inl σ.symm)
      (f.value (((index k hu i).val+1) • w γ)) := by
    rw [grows,hv,σ.symm_apply_apply,f.bases x he,map_pow,map_pow,norm_pow,norm_pow]
    exact one_lt_pow₀ (one_lt_pow₀ hx (Nat.succ_ne_zero _)) f.pos.ne'
  rw [f.projected_eq _ _ hker _ hg,hv]
  change (if σ.symm (σ (f.b (index k hu i) ^ f.M)) = f.b (index k hu i) ^ f.M then
    σ (f.b (index k hu i) ^ c) else 0) = _
  rw [σ.symm_apply_apply,ite_eq_left rfl,f.bases x he,hσ,← map_pow,← map_pow,← pow_mul,
    ← pow_mul,← pow_mul,index_eq, Nat.mul_assoc,hr,mul_comm (i.val+1),mul_assoc]

theorem projection_zero (he : f.incl x = X) (hm : f.M = h*q)
    (hβ : x^h ∈ p.rootSet K) (hw : ∀ γ, f.value (w γ) = γ.val ^ q)
    (hu : 0 < u) (i : Fin (k/u)) {v : Fin f.s → ℤ}
    (hv : v ∉ Set.range (fun γ => ((index k hu i).val+1) • w γ)) :
    f.projected (pick k hu) c v i = 0 := by
  rw [Frame.projected]
  split
  · rename_i hg
    cases hg.choose with
    | inr => rfl
    | inl σ =>
      change (if σ (f.value v) = f.b (index k hu i) ^ f.M then
        σ.symm (f.b (index k hu i) ^ c) else 0) = 0
      apply ite_eq_right
      intro h'
      let γ : p.rootSet K := ⟨σ.symm (x^h),rootSet_mapsTo σ.symm.toAlgHom hβ⟩
      apply hv
      refine ⟨γ,f.value_injective ?_⟩
      rw [character_value f w he hm hw (γ := γ) (σ := σ.symm) rfl,← h',σ.symm_apply_apply]
  · rfl

theorem formula {L : Type} [Field L] (φ : K →+* L) (χ : (Fin f.s → ℤ) → L)
    (hχ : ∀ (n : ℕ) v, χ (n • v) = χ v ^ n) (hx : 1 < ‖f.incl x‖) (he : f.incl x = X) (hm : f.M = h*q)
    (hr : u*c = h*r) (hu : 0 < u) (hker : LinearMap.ker (pick (K := K) k hu) = f.W c)
    (hβ : x^h ∈ p.rootSet K) (hw : ∀ γ, f.value (w γ) = γ.val ^ q)
    (hall : ∀ γ : p.rootSet K, ∃ σ : K ≃ₐ[ℚ] K, γ.val = σ (x^h))
    (hinj : ∀ n : ℕ, 0 < n → Function.Injective (fun γ : p.rootSet K => γ.val^n)) (i : Fin (k/u)) :
    ∑ v ∈ f.support, φ (f.projected (pick k hu) c v i) * χ v =
      ∑ γ, (φ (γ.val^r) * χ (u • w γ)) ^ (i.val+1) := by
  let j := index k hu i
  let V : p.rootSet K → Fin f.s → ℤ := fun γ => (j.val+1) • w γ
  have hv : Function.Injective V := by
    have hq : 0 < q := Nat.pos_of_dvd_of_pos (show q ∣ f.M from hm ▸ dvd_mul_left _ _) f.pos
    intro γ δ heq
    have heq' := congrArg f.value heq
    simp only [V, f.value_pow, hw, ← pow_mul] at heq'
    exact hinj _ (Nat.mul_pos hq (Nat.succ_pos j.val)) heq'
  have hsub : univ.image V ⊆ f.support := by
    intro v hv
    obtain ⟨γ,_,rfl⟩ := mem_image.mp hv
    obtain ⟨σ,hσ⟩ := hall γ
    obtain ⟨v,hv,heq⟩ := f.covers σ j
    have h' : V γ = v := f.value_injective ((character_value f w he hm hw hσ j).trans heq.symm)
    rwa [h']
  rw [← sum_subset hsub, sum_image hv.injOn]
  · refine sum_congr rfl (fun γ _ => ?_)
    obtain ⟨σ,hσ⟩ := hall γ
    dsimp only [V,j]
    rw [character_projection f w hx he hm hr hu hker hw hσ, index_eq, mul_smul,
      hχ, map_pow, mul_pow]
  · intro v _ hnot
    have hnot' : v ∉ Set.range V := fun ⟨γ,h⟩ => hnot (mem_image.mpr ⟨γ,mem_univ _,h⟩)
    rw [projection_zero f w he hm hβ hw hu i hnot',map_zero,zero_mul]

end Sums

/-- The character lattice of the conjugates modulo torsion. -/
def Lattice {ι : Type} [Fintype ι] (y : ι → K) (w : ι → Fin s → ℤ) : Prop :=
  ⊤ ≤ Submodule.span ℤ (Set.range w) ∧
  ∀ m : ι → ℤ, ∑ i, m i • w i = 0 ↔ IsOfFinOrder (∏ i, y i ^ m i)

/-- One list of characters for *all* common powers. -/
theorem survivors (hX : 1 < X) (hk : 0 < k) {x : K} (he : f.incl x = X)
    (hi : IsIntegral ℤ x) (hh : h = Rank.collapse f.incl x)
    (hM : h ∣ f.M) (hu : 0 < u) (hu' : u = h / h.gcd c) :
    ∃ (r : ℕ) (w : (minpoly ℚ (x^h)).rootSet K → Fin f.s → ℤ),
      u*c = h*r ∧ Lattice (fun γ => γ.val) w ∧
      (∀ N, f.pullback (pick k hu) c N = sums (k/u) (scaled f w r u N)) ∧
      ∀ n i, f.projectedValue (pick k hu) c n i =
        ∑ γ : (minpoly ℚ (x^h)).rootSet K, (γ.val ^ (u*(f.M*n+c)/h)) ^ (i.val+1) := by
  let := f.galois
  have hp : 0 < h := Nat.pos_of_dvd_of_pos hM f.pos
  have hx : 1 < ‖f.incl x‖ := by
    rw [he, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact hX
  have hker := pick_kernel f hx he hi hh hM hu hu'
  obtain ⟨r,hr⟩ := (Rank.survives hp u c).mpr (show h / h.gcd c ∣ u from hu' ▸ dvd_refl _)
  obtain ⟨q,hq⟩ := hM
  have hq' : 0 < q := Nat.pos_of_dvd_of_pos (show q ∣ f.M from hq ▸ dvd_mul_left _ _) f.pos
  let p := minpoly ℚ (x^h)
  have hp' : Irreducible p := minpoly.irreducible (Algebra.IsIntegral.isIntegral _)
  let : Fact ((p.map (algebraMap ℚ K)).Splits) := ⟨Normal.splits inferInstance _⟩
  let β : p.rootSet K := ⟨x^h, (mem_rootSet_of_ne hp'.ne_zero).mpr (minpoly.aeval _ _)⟩
  obtain ⟨w,hw,hs⟩ := f.root_span hk he hq p hp' β rfl
  have hβ : 1 < ‖f.incl β.val‖ := by
    change 1 < ‖f.incl (x^h)‖
    rw [map_pow,norm_pow]
    exact one_lt_pow₀ hx hp.ne'
  have hg := (least_exceptional f.incl (x := x)
    (by intro h0; simp [h0] at hx; linarith) hi (hh ▸ hp)).1.2.2
  rw [← hh] at hg
  have hall (i : p.rootSet K) : ∃ σ : K ≃ₐ[ℚ] K, i.val = σ (x^h) := by
    obtain ⟨σ,e,he',he''⟩ := Rank.send_root hp' β i
    exact ⟨σ,by rw [← he',he'']⟩
  have hl (i : p.rootSet K) (hneq : i ≠ β) : ‖f.incl i.val‖ ≤ 1 := by
    obtain ⟨σ,hσ⟩ := hall i
    rw [hσ]
    exact hg σ (fun hi => hneq (Subtype.ext (hσ.trans hi)))
  have hinj (n : ℕ) (hn : 0 < n) : Function.Injective (fun γ : p.rootSet K => γ.val^n) :=
    Rank.powers_injective hp' f.incl.toRingHom β hβ hl hn
  refine ⟨r,w,hr,⟨hs, f.value_relations hq' hw⟩,?_,?_⟩
  · intro N
    funext i
    exact formula f w ((algebraMap ℂ _).comp f.incl.toRingHom) (character N)
      (character_nsmul N) hx he hq hr hu hker β.property hw hall hinj i
  · intro n i
    have heq (m : ℕ) (v) : f.value (m • v)^n = (f.value v^n)^m := by
      rw [f.value_pow, ← pow_mul, ← pow_mul, mul_comm]
    have H := formula f w (RingHom.id K) (fun v => f.value v ^ n) heq
      hx he hq hr hu hker β.property hw hall hinj i
    have hexp : u*(f.M*n+c)/h = r+q*u*n := by
      rw [mul_add,hq,hr,show u*(h*q*n)+h*r = h*(r+q*u*n) by ring, Nat.mul_div_cancel_left _ hp]
    rw [Frame.projectedValue,Finset.sum_apply]
    refine Eq.trans ?_ (H.trans ?_)
    · refine sum_congr rfl (fun v _ => ?_)
      exact mul_comm _ _
    · refine sum_congr rfl (fun γ _ => ?_)
      rw [RingHom.id_apply,f.value_pow,hw,← pow_mul,← pow_mul,← pow_add,hexp,mul_assoc q u n]

end RPH.Survivors
