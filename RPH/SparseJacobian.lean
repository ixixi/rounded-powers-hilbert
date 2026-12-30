module

public import RPH.SparseJacMinor

@[expose] public section


/-! Solve the Jacobian system after omitting any chosen column. The
determinant and all numerators lie in the subring independent of that
variable, even when the product row is present. -/
noncomputable section
open scoped Classical Pointwise
open RPH.Laurent AddMonoidAlgebra
namespace RPH.Sparse

variable {s : ℕ} {I : Type}

/-- Laurent polynomials independent of the variable at index a. -/
def awayRing (a : Fin s) : Subring (R s) where
  carrier := {f | ∀ x ∈ f.coeff.support, atIdx a x = 0}
  zero_mem' := by simp
  one_mem' := by
    intro x hx
    have he : x ∈ ({0} : Finset (Exponent s 0)) := support_coeff_one_subset hx
    rw [Finset.mem_singleton] at he
    subst x
    rfl
  add_mem' := by
    intro f g hf hg x hx
    rcases Finset.mem_union.mp (Finsupp.support_add hx) with h|h
    · exact hf x h
    · exact hg x h
  neg_mem' := by
    intro f hf x hx
    apply hf
    simpa using hx
  mul_mem' := by
    intro f g hf hg x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset f g hx)
    change atIdx a y + atIdx a z = 0
    rw [hf y hy,hg z hz,zero_add]

theorem mono_away {i a : Fin s} (hi : i ≠ a) (e : ℤ) (c : ℂ) :
    mono i e c ∈ awayRing a := by
  intro x hx
  have he : x ∈ ({axis i e} : Finset (Exponent s 0)) := Finsupp.support_single_subset hx
  rw [Finset.mem_singleton] at he
  subst x
  change (Pi.single i e : Fin s → ℤ) a = 0
  simp [Ne.symm hi]

theorem jac_away {i a : Fin s} (hi : i ≠ a) (E : I → ℕ) (A B : I → Fin s → ℂ) (j : I) :
    jac E A B j i ∈ awayRing a :=
  (awayRing a).add_mem (mono_away hi _ _) (mono_away hi _ _)

variable [Fintype I]

/-- Passage to the smaller Laurent subring controls both the determinant
and every cofactor of the selected minor. -/
theorem adjugate_away [DecidableEq I] (a : Fin s) (M : Matrix I I (R s))
    (h : ∀ j i, M j i ∈ awayRing a) :
    M.det ∈ awayRing a ∧ ∀ i j, M.adjugate i j ∈ awayRing a := by
  let N : Matrix I I (awayRing a) := Matrix.of fun j i => ⟨M j i,h j i⟩
  have he : (awayRing a).subtype.mapMatrix N = M := rfl
  constructor
  · rw [← he,← RingHom.map_det]
    exact N.det.property
  · intro i j
    rw [← he,← RingHom.map_adjugate]
    exact (N.adjugate i j).property

/-- Choose a block of columns missing a. -/
theorem choose_columns (hd : Fintype.card I < s) (a : Fin s) :
    ∃ v : I ↪ Fin s, ∀ i, v i ≠ a := by
  have h : Fintype.card I ≤ Fintype.card {i : Fin s // i ≠ a} := by
    rw [Fintype.card_subtype_compl (fun i => i = a), Fintype.card_subtype_eq, Fintype.card_fin]
    omega
  obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨v.trans (Function.Embedding.subtype _),fun i => (v i).property⟩

/-- Extend the column of the adjugate by zero outside the chosen block. -/
def spread (v : I ↪ Fin s) (u : I → R s) (i : Fin s) : R s :=
  ∑ k, if v k = i then u k else 0

theorem spread_sum (v : I ↪ Fin s) (u : I → R s) (w : Fin s → R s) :
    ∑ i, spread v u i * w i = ∑ k, w (v k) * u k := by
  simp only [spread,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp [mul_comm]

theorem spread_away (a : Fin s) (v : I ↪ Fin s) (u : I → R s)
    (hu : ∀ k, u k ∈ awayRing a) (i : Fin s) : spread v u i ∈ awayRing a := by
  apply (awayRing a).sum_mem
  intro k _
  split
  · exact hu k
  · exact (awayRing a).zero_mem

/-- The numerators vanish on the omitted column. No division in the
Laurent ring is needed. -/
theorem omit_column_zero [DecidableEq I] (E : I → ℕ) (hi : Function.Injective E) (hd : Fintype.card I < s)
    (A B : I → Fin s → ℂ) (ha : ∀ j i, A j i ≠ 0)
    (hb : ∀ j, E j = 0 → ∀ i, B j i = 0) (a : Fin s) (j : I) :
    ∃ (D : R s) (U : Fin s → R s), D ≠ 0 ∧ U a = 0 ∧
      D ∈ awayRing a ∧ (∀ i, U i ∈ awayRing a) ∧
      ∀ k, (∑ i, U i * jac E A B k i) = if k = j then D else 0 := by
  obtain ⟨v,hv⟩ := choose_columns hd a
  let M := jacMinor v E A B
  obtain ⟨hm,hu⟩ := adjugate_away a M (fun k i => jac_away (hv i) E A B k)
  refine ⟨M.det,spread v (fun k => M.adjugate k j),minor_ne_zero v E hi A B ha hb,?_,hm,
    spread_away a v _ (fun k => hu k j),?_⟩
  · exact Finset.sum_eq_zero fun k _ => ite_eq_right (hv k)
  · intro k
    rw [spread_sum]
    change ∑ i, M k i * M.adjugate i j = _
    rw [← Matrix.mul_apply,Matrix.mul_adjugate,Matrix.smul_apply,Matrix.one_apply,
      smul_eq_mul,mul_ite,mul_one,mul_zero]

theorem omit_column [DecidableEq I] (E : I → ℕ) (hi : Function.Injective E) (hd : Fintype.card I < s)
    (A B : I → Fin s → ℂ) (ha : ∀ j i, A j i ≠ 0)
    (hb : ∀ j, E j = 0 → ∀ i, B j i = 0) (a : Fin s) (j : I) :
    ∃ (D : R s) (U : Fin s → R s), D ≠ 0 ∧
      (∀ x ∈ D.coeff.support, atIdx a x = 0) ∧
      (∀ i, ∀ x ∈ (U i).coeff.support, atIdx a x = 0) ∧
      ∀ k, (∑ i, U i * jac E A B k i) = if k = j then D else 0 := by
  obtain ⟨D,U,hD,_,hd',hu,he⟩ := omit_column_zero E hi hd A B ha hb a j
  exact ⟨D,U,hD,hd',hu,he⟩

end RPH.Sparse
