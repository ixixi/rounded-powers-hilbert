module

public import RPH.Regular

@[expose] public section


/-! An elimination polynomial listing the values of V on the zeros of H. -/
noncomputable section
open Polynomial
namespace RPH.Critical

variable {R S K : Type} [CommRing R] [CommRing S] [Field K] [IsAlgClosed K]
variable {m n : ℕ} {H V : K[X]}

def values (m n : ℕ) (H V : R[X]) : R[X] :=
  resultant (H.map C) (C X - V.map C) m n

theorem values_map (m n : ℕ) (P Q : R[X]) (φ : R →+* S) :
    (values m n P Q).map φ = values m n (P.map φ) (Q.map φ) := by
  change mapRingHom φ (resultant _ _ m n) = _
  have h : (mapRingHom φ).comp C = C.comp φ := by ext; simp
  rw [← resultant_map_map,Polynomial.map_sub,Polynomial.map_map,Polynomial.map_map,h,
    ← Polynomial.map_map,← Polynomial.map_map,map_C]
  rw [show mapRingHom φ X = X from Polynomial.map_X φ]
  rfl

theorem values_product (hh : H.natDegree = m) (hv : V.natDegree ≤ n) :
    values m n H V = C (H.leadingCoeff ^ n) *
      ((H.roots.map V.eval).map fun x => X - C x).prod := by
  have hs := IsAlgClosed.splits H
  have hd : (H.map C).natDegree = m :=
    (natDegree_map_eq_of_injective C_injective H).trans hh
  have hn : (C X - V.map C).natDegree ≤ n := (natDegree_sub_le _ _).trans
    (max_le (by simp) (natDegree_map_le.trans hv))
  rw [values,← hd,resultant_eq_prod_eval _ _ _ hn (hs.map C),
    leadingCoeff_map_of_injective C_injective,hs.roots_map_of_injective C_injective,
    Multiset.map_map,Multiset.map_map,map_pow]
  congr 3
  funext x
  simp only [Function.comp_apply,eval_sub,eval_C,eval_map_apply]

theorem values_spec (hm : 0 < m) (hh : H.natDegree = m) (hv : V.natDegree ≤ n) :
    (values m n H V).natDegree = m ∧ (values m n H V).roots = H.roots.map V.eval := by
  have hn : H ≠ 0 := by intro h; simp [h] at hh; omega
  have hl := pow_ne_zero n (leadingCoeff_ne_zero.mpr hn)
  rw [values_product hh hv,natDegree_C_mul hl,roots_C_mul _ hl,
    roots_multiset_prod_X_sub_C,natDegree_multiset_prod_X_sub_C_eq_card,Multiset.card_map,
    ← (IsAlgClosed.splits H).natDegree_eq_card_roots,hh]
  exact ⟨rfl,rfl⟩

theorem value_iff (hm : 0 < m) (hh : H.natDegree = m) (hv : V.natDegree ≤ n) (z : K) :
    (values m n H V).eval z = 0 ↔ ∃ x, H.eval x = 0 ∧ V.eval x = z := by
  obtain ⟨hd,hr⟩ := values_spec hm hh hv
  have hn : H ≠ 0 := by intro h; simp [h] at hh; omega
  have hu : values m n H V ≠ 0 := by intro h; simp [h] at hd; omega
  simp only [← IsRoot.def,← mem_roots hu,hr,Multiset.mem_map,mem_roots hn]

def Simple (H V : K[X]) : Prop :=
  H.Separable ∧ Set.InjOn V.eval {x | H.eval x = 0}

theorem simple_iff (hm : 0 < m) (hh : H.natDegree = m) (hv : V.natDegree ≤ n) :
    (values m n H V).Separable ↔ Simple H V := by
  obtain ⟨hd,hr⟩ := values_spec hm hh hv
  have hn : H ≠ 0 := by intro h; simp [h] at hh; omega
  have hu : values m n H V ≠ 0 := by intro h; simp [h] at hd; omega
  rw [← nodup_roots_iff_of_splits hu (IsAlgClosed.splits _),hr,Simple,
    ← nodup_roots_iff_of_splits hn (IsAlgClosed.splits _)]
  constructor
  · intro h
    exact ⟨h.of_map _,fun _ hx _ hy => Multiset.inj_on_of_nodup_map h _
      ((mem_roots hn).mpr hx) _ ((mem_roots hn).mpr hy)⟩
  · rintro ⟨h,hi⟩
    exact h.map_on fun _ hx _ hy => hi ((mem_roots hn).mp hx) ((mem_roots hn).mp hy)

end RPH.Critical
