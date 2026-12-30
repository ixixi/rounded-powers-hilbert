module

public import RPH.BoxObservation
public import RPH.FixedSpecialization

@[expose] public section


/-! Exact local logarithmic growth in the translated Laurent coordinates. -/
noncomputable section
open NumberField Filter Module Height RPH.Laurent RPH.Projection RPH.Moving
open RPH.Parameters RPH.GenericGerms RPH.GenericBounds RPH.GenericLaurent RPH.GenericObservations
open RPH.GenericTranslation RPH.WeightedTranslation RPH.Weighted RPH.GenericIndependence
open RPH.Box AddMonoidAlgebra
open scoped Classical Topology
namespace RPH.SimplePrime

/-- A pivot yields a pointwise lower bound. Only the unchanged rows
need upper bounds in this step. -/
theorem exchange_lower {E V ι ν : Type} [Field E] [AddCommGroup V] [Module E V]
    [Fintype ι] [Fintype ν] (b : ν → Basis ι E V)
    (L : ν → V → ℕ → ℝ) (w : ν → ι → ℝ)
    (hlower : MovingLower E L ι)
    (hupper : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ v i, L v (b v i) n ≤ w v i + ε)
    (hprod : ∀ i, ∑ v, w v i = 0)
    (v : ν) (i : ι) (r : V) (hpivot : (b v).repr r i ≠ 0)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, w v i - δ < L v r n := by
  let rows : ν → ι → V := fun u =>
    if u = v then Function.update (⇑(b v)) i r else ⇑(b u)
  have hind (u) : LinearIndependent E (rows u) := by
    by_cases h : u = v
    · subst u
      simpa [rows] using exchange_independent (b v) r i hpivot
    · simpa [rows,h] using (b u).linearIndependent
  let M : ℝ := (Fintype.card ν : ℝ) * (Fintype.card ι : ℝ)
  have hm : 0 ≤ M := by unfold M; positivity
  let ε := δ / (M+2)
  have hε : 0 < ε := div_pos (hδ) (by positivity)
  filter_upwards [hlower rows hind ε hε,hupper ε hε] with n hn hu
  have hle (u : ν) (j : ι) : L u (rows u j) n ≤
      w u j + ε + if u = v then (if j = i then L v r n - w v i else 0) else 0 := by
    by_cases h : u = v
    · subst u
      by_cases h' : j = i
      · subst j
        simp only [rows, ite_true, Function.update_self]
        linarith
      · simpa [rows,h', Function.update_of_ne h'] using hu v j
    · simpa [rows,h] using hu u j
  have hs := hn.trans (Finset.sum_le_sum (fun u _ =>
    Finset.sum_le_sum (fun j _ => hle u j)))
  have hs₀ : ∑ u, ∑ j, w u j = 0 := by rw [Finset.sum_comm]; simp [hprod]
  have hdelta : (∑ u : ν, ∑ j : ι,
      if u = v then (if j = i then L v r n - w v i else 0) else 0) = L v r n - w v i := by
    simp
  simp only [Finset.sum_add_distrib, hs₀, hdelta, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← mul_assoc] at hs
  have hc : ε * (M+2) = δ :=
    div_mul_cancel₀ _ (by positivity)
  change -ε ≤ 0 + M * ε + (L v r n - w v i) at hs
  linarith

variable {E K : Type} [Field E] [Field K] [NumberField K] {S : Finset (FinitePlace K)}
  {k p l c : ℕ} {a : ℕ → Fin k → ℝ} (f : LocalFrame a K) (P : Split (f.W c) p l)
  (φ : E →+* Sequences K) (z : ℕ → Fin k → ℤ) {m : ℕ → ℕ}

theorem shift_box {s : ℕ} {T : Finset (Exponent s l)}
    (σ : RingOf E s l ≃ₐ[E] RingOf E s l)
    (h : ∀ F, (σ F).coeff.support ⊆ T ↔ F.coeff.support ⊆ T) :
    ∃ b : Basis T E (Space E T), (∀ x, (b x).val = σ.symm (single x.val 1)) ∧
      ∀ (F : Space E T) x, b.repr F x = (σ F.val).coeff x.val := by
  let u : Space E T ≃ₗ[E] Space E T :=
    { toFun := fun x => ⟨σ x.val, (h _).mpr x.property⟩
      invFun := fun y => ⟨σ.symm y.val, (h (σ.symm y.val)).mp (by rw [AlgEquiv.apply_symm_apply]; exact y.property)⟩
      left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (σ.apply_symm_apply x.val)
      map_add' := fun x y => Subtype.ext (map_add σ x.val y.val)
      map_smul' := fun a x => Subtype.ext (map_smul σ.toLinearEquiv a x.val) }
  refine ⟨(Box.basis E T).map u.symm, fun x => ?_, fun F x => ?_⟩
  · change σ.symm (Box.basis E T x).val = _
    rw [Box.basis_apply]
  · rfl


theorem sum_upper {ι : Type} [Fintype ι] [Nonempty ι]
    (w : Moving.Place S) (hm : StrictMono m) (y : ι → ℕ → K)
    (h : ∀ᶠ n in atTop, ∑ i, y i n ≠ 0)
    (hy : ∀ i, ∀ᶠ n in atTop, y i n ≠ 0) (D : ℝ)
    (hu : ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, localLog w (y i n) / (m n : ℝ) ≤ D + ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, localLog w (∑ i, y i n) / (m n : ℝ) < D + ε := by
  let C := weight w * Real.log (Fintype.card ι) / (Module.finrank ℚ K:ℝ)
  have hp : 0 < weight w := by
    cases w with
    | inl w => change 0 < (w.mult:ℝ); exact_mod_cast InfinitePlace.mult_pos (w := w)
    | inr => exact zero_lt_one
  have hd : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  filter_upwards [h, eventually_all.mpr hy, eventually_all.mpr (fun i => hu i _ (half_pos hε)),
    (sublinear_const hm C).eventually (gt_mem_nhds (half_pos hε))] with n hn hne hu hc
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => absolute w (y j n)) Finset.univ_nonempty
  have hle : absolute w (∑ j, y j n) ≤ (Fintype.card ι : ℝ) * absolute w (y i n) := by
    refine (AbsoluteValue.sum_le _ _ _).trans ?_
    simpa using Finset.sum_le_sum hi
  have hlog := Real.log_le_log ((absolute w).pos hn) hle
  rw [Real.log_mul (by positivity) ((absolute w).pos (hne i)).ne'] at hlog
  have h' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hp.le) hd.le
  rw [mul_add,add_div] at h'
  change localLog w _ ≤ C + localLog w _ at h'
  refine (div_le_div_of_nonneg_right h' (Nat.cast_nonneg (m n))).trans_lt ?_
  rw [add_div]
  change C / (m n:ℝ) < ε / 2 at hc
  linarith [hu i]

variable [Algebra K E]
  (hφ : ∀ x : K, φ (algebraMap K E x) = emit K (fun _ => x))
  (hm : StrictMono m)
  (he : Sublinear (fun n => f.M*m n+c)
    (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))))
  (hs : SmallMap m φ)
  (hu : ∀ F, F ≠ 0 → IsUnit (observe f φ P z m F))
  (G : Sequences K →ₗ[K] (ℕ → K)) (hG : ∀ x, emit K (G x) = x)

include hφ hm he hs hu hG in
theorem moving_box (st : FixedST K) (had : Weighted.Admissible f S)
    (T : Finset (Exponent f.s l)) [Nonempty T] :
    MovingLower E (fun (v : Moving.Place S) (x : Space E T) n =>
      localLog v (G (observe f φ P z m x.val) n) / (m n : ℝ)) T := by
  let _ := φ.toAlgebra
  let θ := observe f φ P z m
  let U : Space E T →ₗ[E] Sequences K :=
    { toFun := fun x => θ x
      map_add' := fun x y => map_add θ _ _
      map_smul' := fun a x => by
        change θ (a • x.val) = a • θ x.val
        rw [Algebra.smul_def,Algebra.smul_def,map_mul,show θ (algebraMap E _ a) = φ a from
          eval_constant _ _ _ _ _ _]
        rfl }
  have hin : Function.Injective U := by
    apply (injective_iff_map_eq_zero U).mpr
    intro x hx
    by_contra hn
    exact (hu x.val (fun h => hn (Subtype.ext h))).ne_zero hx
  let e := LinearEquiv.ofInjective U hin
  have hn : ∀ w ∈ U.range, w ≠ 0 → IsUnit w := by
    rintro _ ⟨x,rfl⟩ hx
    exact hu x.val (fun h => hx ((congrArg θ h).trans (map_zero θ)))
  let i : T → GenericBox.Index f.s l := fun x => (tor x.val,aff x.val)
  have eq (j : T) : ((Box.basis E T).map e j).val = mon (tG f m) (zG f P z m) (i j) := by
    change observe f φ P z m (Box.basis E T j).val = _
    rw [Box.basis_apply,observe,eval_single,map_one,one_mul]; rfl
  obtain ⟨C,hC,hgrowth⟩ := observed_growth f G hG P z hm he i
  have hout := observed_outside f G hG P z m i (fun w hw j => had w hw _)
  have h := stable_moving st φ hφ G hG S hm.tendsto_atTop (fun a => hs a _ (hG _).symm)
    U.range hn T ((Box.basis E T).map e) (by simp only [eq]; exact hout)
    C hC (by simp only [eq]; exact hgrowth)
  intro r hr
  exact h (fun v => e ∘ r v) (fun v => (hr v).map' e.toLinearMap
    (LinearMap.ker_eq_bot.mpr e.injective))


include hφ hm he hs hu hG in
theorem upper_box {T : Finset (Exponent f.s l)} (v : Moving.Place S)
    (b : Basis T E (Space E T))
    (hb : ∀ x, (b x).val = (transform f E P v).symm (single x.val 1))
    (F : Space E T) (hF : F.val ≠ 0)
    (D : ℝ) (hw : ∀ i ∈ (b.repr F).support, omega f l v i.val ≤ D)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, localLog v (G (observe f φ P z m F.val) n) / (m n : ℝ) < D + δ := by
  let θ := observe f φ P z m
  let A := (b.repr F).support
  have hr : b.repr F ≠ 0 := (map_ne_zero_iff _ b.repr.injective).mpr
    (fun h => hF (congrArg Subtype.val h))
  let _ : Nonempty A := by
    obtain ⟨a,ha⟩ := Finsupp.support_nonempty_iff.mpr hr
    exact ⟨⟨a,ha⟩⟩
  let q (i : A) := (b.repr F) i.val
  let x (i : A) := G (θ (b i.val).val)
  let y (i : A) := G (φ (q i))
  let r (i : A) := y i * x i
  have heq : emit K (∑ i : A, r i) = emit K (G (θ F.val)) := by
    rw [hG, map_sum]
    have heq' : (∑ i : A, q i • b i.val) = F := by
      simpa only [q,A,Finset.attach_eq_univ,Finsupp.sum] using
        (Finset.sum_attach A (fun i => b.repr F i • b i)).trans (b.linearCombination_repr F)
    conv_rhs => rw [← heq']
    rw [Submodule.coe_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_smul_of_tower,Algebra.smul_def,map_mul θ,
      show θ (algebraMap E _ (q i)) = φ (q i) from eval_constant _ _ _ _ _ _]
    simp only [r,y,x,map_mul,hG]
  have hv : ∀ᶠ n in atTop, (∑ i : A, r i n) = G (θ F.val) n := by
    simpa only [Finset.sum_apply] using (show ∀ᶠ n in atTop, (∑ i : A, r i) n = G (θ F.val) n
      from emit_eq.mp heq)
  have hn : ∀ᶠ n in atTop, ∑ i : A, r i n ≠ 0 := by
    have hn' : ∀ᶠ n in atTop, G (θ F.val) n ≠ 0 := unit_nonzero (by rw [hG]; exact hu _ hF)
    filter_upwards [hv,hn'] with n h hn
    exact h ▸ hn
  have hx (i : A) : ∀ᶠ n in atTop, x i n ≠ 0 := by
    apply unit_nonzero
    rw [show emit K (x i) = θ _ from hG _]
    exact hu _ (fun h => b.ne_zero i.val (Subtype.ext h))
  have hy (i : A) : ∀ᶠ n in atTop, y i n ≠ 0 := by
    apply unit_nonzero
    rw [show emit K (y i) = φ _ from hG _]
    exact (isUnit_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp i.property)).map φ
  have hr' (i : A) : ∀ᶠ n in atTop, r i n ≠ 0 :=
    ((hy i).and (hx i)).mono fun n h => mul_ne_zero h.1 h.2
  have hbound (i : A) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
      localLog v (r i n) / (m n : ℝ) ≤ D + ε := by
    have hsmall := local_small v (hy i) (hs (q i) _ (hG _).symm)
    have hlocal := WeightedObservation.local_upper f P φ z hφ hm he hu v i.val.val
      (y := x i) ((hG _).trans (congrArg θ (hb i.val))) (half_pos hε)
    filter_upwards [hy i,hx i,hsmall.eventually (gt_mem_nhds (half_pos hε)),hlocal] with n hy hx hc hl
    change localLog v (y i n * x i n) / _ ≤ _
    change localLog v (y i n) / (m n:ℝ) < ε/2 at hc
    rw [localLog_mul v hy hx,add_div]
    linarith [hw i.val i.property]
  filter_upwards [sum_upper v hm r hn hr' D hbound δ hδ,hv] with n h hv
  rw [hv] at h
  exact h

include hφ hm he hs hu hG in
theorem local_growth_aux (st : FixedST K) (hpos : 0 < f.s)
    (had : Weighted.Admissible f S) (v : Moving.Place S) (F : RingOf E f.s l) (hF : F ≠ 0) :
    Tendsto (fun n => localLog v (G (observe f φ P z m F) n) / (m n : ℝ)) atTop
      (𝓝 (theta f P v F)) := by
  obtain ⟨L,hL,_,hp⟩ := common_facet (E := E) f P S
  obtain ⟨B,hB⟩ := Finite.exists_le
    (fun x : ↥F.coeff.support × Face f.s => (forms L x.2 x.1.val).toNat)
  let T := region f.s l L B
  have hmem : F.coeff.support ⊆ T := by
    intro x hx
    apply (region_eq hL hpos x).mpr
    intro j
    have hh : (forms L j x).toNat ≤ B := hB (⟨x,hx⟩,j)
    omega
  have hstable (u : Moving.Place S) (H : RingOf E f.s l) :
      (transform f E P u H).coeff.support ⊆ T ↔ H.coeff.support ⊆ T := by
    have eq (R : RingOf E f.s l) : R.coeff.support ⊆ T ↔
        ∀ i, ∀ x ∈ R.coeff.support, forms L i x ≤ B :=
      ⟨fun h i x hx => (region_eq hL hpos _).mp (h hx) i,
        fun h x hx => (region_eq hL hpos _).mpr fun i => h i x hx⟩
    rw [eq,eq]
    exact forall_congr' fun i => hp u i.1 i.2 H _
  choose b hb hc using fun u => shift_box (transform f E P u) (hstable u)
  obtain ⟨x,hx,hd⟩ := theta_leads f P hF v
  let i : T := ⟨x,(hstable v F).mpr hmem hx.1⟩
  let _ : Nonempty T := ⟨i⟩
  let F₀ : Space E T := ⟨F,hmem⟩
  have hpiv : (b v).repr F₀ i ≠ 0 := by rw [hc]; exact Finsupp.mem_support_iff.mp hx.1
  let w (u : Moving.Place S) (j : T) := omega f l u j.val
  have hlo := moving_box f P φ z hφ hm he hs hu G hG st had T
  have hhigh (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ u j,
      localLog u (G (observe f φ P z m (b u j).val) n) / (m n : ℝ) ≤ w u j + ε :=
    eventually_all.mpr fun u => eventually_all.mpr fun j =>
      WeightedObservation.local_upper f P φ z hφ hm he hu u j.val
        ((hG _).trans (congrArg (observe f φ P z m) (hb u j))) hε
  have hw (j) (hj : j ∈ ((b v).repr F₀).support) : w v j ≤ theta f P v F := by
    rw [hd]
    apply hx.weight
    rw [Finsupp.mem_support_iff,hc] at hj
    exact Finsupp.mem_support_iff.mpr hj
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have h₁ := exchange_lower b _ w hlo hhigh (fun j => sum_omega f had j.val) v i F₀ hpiv δ hδ
  have h₂ := upper_box f P φ z hφ hm he hs hu G hG v (b v) (hb v) F₀ hF _ hw δ hδ
  filter_upwards [h₁,h₂] with n h₁ h₂
  rw [Real.dist_eq,abs_lt]
  change omega f l v x - δ < localLog v (G (observe f φ P z m F) n) / (m n : ℝ) at h₁
  change localLog v (G (observe f φ P z m F) n) / (m n : ℝ) < theta f P v F + δ at h₂
  rw [← hd] at h₁
  constructor <;> linarith


include hφ hm he hs in
/-- For any small coefficient field, every representative of a nonzero
Laurent polynomial has the predicted logarithmic growth, including at
the finite places in the admissible set. -/
theorem local_growth [Countable E] (hpos : 0 < f.s) (had : Weighted.Admissible f S)
    (v : Moving.Place S) (F : RingOf E f.s l) (hF : F ≠ 0)
    (y : ℕ → K) (hy : emit K y = observe f φ P z m F) :
    (∀ᶠ n in atTop, y n ≠ 0) ∧
    Tendsto (fun n => localLog v (y n) / (m n : ℝ)) atTop (𝓝 (theta f P v F)) := by
  let _ : CharZero E := charZero_of_injective_ringHom (algebraMap K E).injective
  obtain ⟨G,hG⟩ := lift_exists K
  have hall (H : RingOf E f.s l) (hH : H ≠ 0) : IsUnit (observe f φ P z m H) := by
    let u := fun i => G (φ (H.coeff i))
    have hn := Genericity.nonzero f (Specialization.fixed K) φ hφ P z hm he hs H.coeff
      (fun e => hH (AddMonoidAlgebra.ext e)) u (fun i _ => (hG _).symm)
    let w := fun n => ∑ i ∈ H.coeff.support,
      u i n * mon (atT f (m n)) (atZ f P z (m n)) i
    suffices observe f φ P z m H = emit K w by rw [this]; exact unit_of_nonzero hn
    rw [observe,evaluate]
    have eq (i : Exponent f.s l) : φ (H.coeff i) * mon (tG f m) (zG f P z m) i =
        emit K (fun n => u i n * mon (atT f (m n)) (atZ f P z (m n)) i) := by
      rw [← show emit K (u i) = φ (H.coeff i) from hG _]
      have hm' := emit_mon (fun n => atT f (m n)) (fun n => atZ f P z (m n)) i
      rw [show mon (tG f m) (zG f P z m) i = _ from hm',← map_mul]
      rfl
    simp only [eq,← map_sum]
    congr 1
    funext n
    simp [w,Finset.sum_apply]
  refine ⟨unit_nonzero (by rw [hy]; exact hall F hF),?_⟩
  apply (local_growth_aux f P φ z hφ hm he hs hall G hG (Specialization.fixed K)
    hpos had v F hF).congr'
  filter_upwards [emit_eq.mp ((hG _).trans hy.symm)] with n h
  rw [h]


include hm he in
/-- At a minimal parameter closure, choose one evaluation map before
quantifying over the polynomials, the admissible sets and the places. -/
theorem parameter_growth {ι : Type} [Finite ι] (hpos : 0 < f.s)
    (x : ℕ → ι → K) (hx : Generic x)
    (hh : ∀ i, Sublinear m (fun n => logHeight₁ (x n i))) :
    let _ := prime x hx
    let A := MvPolynomial ι K ⧸ equations x
    let L := FractionRing A
    let ρ := (algebraMap A L).comp ((Ideal.Quotient.mk (equations x)).comp MvPolynomial.C)
    let _ := ρ.toAlgebra
    ∃ ψ : L →+* Sequences K,
      (∀ Q : MvPolynomial ι K, ψ (algebraMap A L (Ideal.Quotient.mk (equations x) Q)) = ev x Q) ∧
      ∀ (F : RingOf L f.s l), F ≠ 0 → ∀ (y : ℕ → K), emit K y = observe f ψ P z m F →
        (∀ᶠ n in atTop, y n ≠ 0) ∧ ∀ (T : Finset (FinitePlace K)), Weighted.Admissible f T →
          ∀ v : Moving.Place T, Tendsto (fun n => localLog v (y n) / (m n : ℝ)) atTop
            (𝓝 (theta f P v F)) := by
  intro _ A L ρ _
  let _ : Countable L := Genericity.countable_field (equations x)
  obtain ⟨ψ,hψ,_⟩ := small_field x hm hh hx
  refine ⟨ψ,hψ,fun F hF y hy => ?_⟩
  have hc (a : K) : ψ (algebraMap K L a) = emit K (fun _ => a) := by
    change ψ (algebraMap A L (Ideal.Quotient.mk (equations x) (MvPolynomial.C a))) = _
    rw [hψ]
    change emit K (fun n => MvPolynomial.eval (x n) (MvPolynomial.C a)) = _
    simp only [MvPolynomial.eval_C]
  have hs := GenericAlgebraic.parameter_heights x hx hm hh ψ hψ
  have hh' (T) (had : Weighted.Admissible f T) (v : Moving.Place T) :=
    local_growth f P ψ z hc hm he hs hpos had v F hF y hy
  obtain ⟨T,hT⟩ := admissible_exists f
  exact ⟨(hh' T hT (.inl (Classical.arbitrary _))).1,fun S hS v => (hh' S hS v).2⟩

end RPH.SimplePrime
