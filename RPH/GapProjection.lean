module

public import RPH.GapTrace
public import RPH.LocalPower
public import RPH.Survivors

@[expose] public section


/-! The trace projection on a two-coordinate frame. -/
noncomputable section
open Polynomial RPH.Edge RPH.Laurent RPH.GenericLaurent RPH.Survivors
open scoped Classical
namespace RPH.SimplePrime.Gap

variable {K : Type} [Field K] [NumberField K] {x : K} {β : ℝ}

theorem small (s : K →ₐ[ℚ] ℂ) [IsGalois ℚ K] (he : s x = (β : ℂ))
    (ht : Main.Pisot β ∨ Main.Salem β) : Small s x :=
  ht.elim (fun h => ((Main.types he h.1).1.mp h).2.1)
    (fun h => ((Main.types he h.1).2.mp h).2.1)

theorem simple_power (s : K →ₐ[ℚ] ℂ) [IsGalois ℚ K] (he : s x = (β : ℂ))
    (ht : Main.Pisot β ∨ Main.Salem β) (n : ℕ) (hn : 0 < n) :
    Function.Injective (fun i : Roots x => i.val ^ n) := by
  let : Fact (((minpoly ℚ x).map (algebraMap ℚ K)).Splits) := ⟨Normal.splits inferInstance _⟩
  exact Rank.powers_injective (minpoly.irreducible (Algebra.IsIntegral.isIntegral _))
    s.toRingHom (principal x) (lift_norm he (ht.elim (·.1) (·.1)))
    (root_bound (small s he ht)) hn

variable (f : Frame (consecutive β 2) K) (he : f.incl x = (β : ℂ))
  (ht : Main.Pisot β ∨ Main.Salem β)

include he in
theorem characters : ∃ w : Roots x → Fin f.s → ℤ,
    (∀ i, f.value (w i) = i.val ^ f.M) ∧ ⊤ ≤ Submodule.span ℤ (Set.range w) := by
  let _ := f.galois
  let : Fact (((minpoly ℚ x).map (algebraMap ℚ K)).Splits) := ⟨Normal.splits inferInstance _⟩
  exact f.root_span (by decide) he (one_mul f.M).symm _
    (minpoly.irreducible (Algebra.IsIntegral.isIntegral _)) (principal x) (pow_one x).symm

include he ht in
theorem collapse_eq_one : Rank.collapse f.incl x = 1 := by
  let _ := f.galois
  have hx : x ≠ 0 := by
    have hb := lift_norm he (ht.elim (·.1) (·.1))
    rintro rfl
    simp at hb
    exact (not_lt_of_ge zero_le_one) hb
  apply Nat.eq_one_of_dvd_one
  rw [Rank.collapse_dvd _ hx]
  intro σ hσ
  rw [pow_one]
  exact by_contra fun hn => hσ.not_ge (small f.incl he ht σ hn)

include he ht in
theorem W_bot (c : ℕ) : f.localFrame.W c = ⊥ := by
  have h := collapse_eq_one f he ht
  have hi := (lift_integral he).mpr (ht.elim (·.2.1) (·.2.1))
  have hx := lift_norm he (ht.elim (·.1) (·.1))
  ext z
  rw [f.localFrame_W,Frame.W,f.bases x he,
    Rank.differences_iff _ hx hi f.pos (by simp [h]),h,Submodule.mem_bot]
  simp only [one_dvd,true_implies]
  exact ⟨fun e => funext e,fun e i => congrFun e i⟩

theorem monomial_eq {s : ℕ} (x : K) (w : Roots x → Fin s → ℤ) (c : ℕ) (i : Roots x) :
    monomial x w c i = algebraMap K (RingOf K s 0) (i.val ^ c) * torusMon K 0 (w i) := by
  change _ = AddMonoidAlgebra.single 0 _ * AddMonoidAlgebra.single _ _
  rw [AddMonoidAlgebra.single_mul_single,zero_add,mul_one]
  rfl

include he ht in
theorem projected {w : Roots x → Fin f.s → ℤ} (hw : ∀ i, f.value (w i) = i.val ^ f.M)
    (c : ℕ) (j : Fin 2) :
    (∑ u ∈ f.support, algebraMap K (RingOf K f.s 0) (f.localFrame.projected LinearMap.id c u j) *
      torusMon K 0 u) = ∑ i : Roots x, monomial x w c i ^ (j.val+1) := by
  let _ := f.galois
  let R := RingOf K f.s 0
  let L := FractionRing R
  let e := algebraMap R L
  have hχ (n : ℕ) (v : Fin f.s → ℤ) : e (torusMon K 0 (n • v)) = e (torusMon K 0 v) ^ n := by
    rw [← map_pow,torusMon,torusMon,AddMonoidAlgebra.single_pow,one_pow]
    have hv : n • (exponent v 0 : Exponent f.s 0) = exponent (n • v) 0 := by
      change exponent (n • v) (n • (0 : Fin 0 → ℕ)) = _
      rw [smul_zero]
    rw [hv]
  have hid : pick (K := K) 2 (by decide : 0 < 1) = LinearMap.id := by
    apply LinearMap.ext
    intro z
    funext i
    change z (index 2 (by decide : 0 < 1) i) = z i
    congr 1
    apply Fin.ext
    simp [index]
  have hk : LinearMap.ker (pick (K := K) 2 (by decide : 0 < 1)) = f.W c := by
    rw [hid,LinearMap.ker_id,← f.localFrame_W,W_bot f he ht]
  have ht' := formula f w (e.comp (algebraMap K R)) (fun v => e (torusMon K 0 v))
    hχ (lift_norm he (ht.elim (·.1) (·.1))) he (one_mul f.M).symm (r := c) rfl
    (by decide : 0 < 1) hk (by rw [pow_one]; exact (principal x).property) hw
    (by rw [pow_one]; exact conjugate x) (simple_power f.incl he ht) j
  apply IsFractionRing.injective R L
  simp only [f.localFrame_projected,monomial_eq,map_sum,map_mul,map_pow]
  simpa only [hid,one_smul,RingHom.comp_apply,map_pow,e,R,L] using ht'

end RPH.SimplePrime.Gap
