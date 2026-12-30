module

public import RPH.BoxRatio

@[expose] public section


/-! Coordinate spaces cut out by finite supports and the signed row correction. -/
noncomputable section
open RPH.Laurent Module AddMonoidAlgebra
open scoped Classical
namespace RPH.Box
variable {s l L B : ℕ} {E J : Type} [Field E]

abbrev Space (E : Type) [Field E] (S : Finset (Exponent s l)) :=
  ↥(supported E E (↑S : Set (Exponent s l)))

def basis (E : Type) [Field E] (S : Finset (Exponent s l)) : Basis S E (Space E S) :=
  Basis.ofRepr (supportedEquivFinsupp (↑S : Set (Exponent s l)))

theorem basis_apply (E : Type) [Field E] (S : Finset (Exponent s l)) (x : ↥S) :
    (basis E S x).val = single x.val 1 := by
  apply AddMonoidAlgebra.ext
  exact Finsupp.supportedEquivFinsupp_symm_single
    (R := E) (↑S : Set (Exponent s l)) x (1 : E)

instance finite_space (E : Type) [Field E] (S : Finset (Exponent s l)) :
    FiniteDimensional E (Space E S) := Module.Finite.of_basis (basis E S)

theorem dimension (E : Type) [Field E] (S : Finset (Exponent s l)) :
    finrank E (Space E S) = S.card := by
  rw [finrank_eq_card_basis (basis E S),Fintype.card_coe]

def corrections [Fintype J] (L : ℕ) (P : J → RingOf E s l) (i : Face s) : ℤ :=
  let U := Finset.univ.biUnion fun j => (P j).coeff.support
  if h : U.Nonempty then U.sup' h (forms L i) else 0

theorem maximum [Fintype J] (L : ℕ) (P : J → RingOf E s l) (hP : ∃ j, P j ≠ 0) :
    RowMax (forms L) P (corrections L P) := by
  let U := Finset.univ.biUnion fun j => (P j).coeff.support
  have hn : U.Nonempty := by
    obtain ⟨j,hj⟩ := hP
    obtain ⟨x,hx⟩ := Finsupp.support_nonempty_iff.mpr
      (show (P j).coeff ≠ 0 from fun e => hj (AddMonoidAlgebra.ext e))
    exact ⟨x,Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hx⟩⟩
  have eq (i : Face s) : corrections L P i = U.sup' hn (forms L i) := dite_eq_left hn
  constructor
  · intro i j x hx
    rw [eq]
    exact Finset.le_sup' (forms L i) (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hx⟩)
  · intro i
    obtain ⟨x,hx,he⟩ := Finset.exists_mem_eq_sup' hn (forms L i)
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hx
    exact ⟨j,x,hj,(eq i |>.trans he).symm⟩

theorem allowed_iff (P : J → RingOf E s l) {c : Face s → ℤ}
    (hc : RowMax (forms L) P c) (hs : 0 < s) (hL : 0 < L) (B : ℕ)
    (u : RingOf E s l) :
    (∀ j, (u * P j).coeff.support ⊆ region s l L B) ↔
      u.coeff.support ⊆ corrected l L B c := by
  rw [show (∀ j, (u * P j).coeff.support ⊆ region s l L B) ↔
      ∀ i j, ∀ y ∈ (u * P j).coeff.support, forms L i y ≤ (B : ℤ) from
    ⟨fun h i j y hy => (region_eq hL hs _).mp (h j hy) i,
     fun h j y hy => (region_eq hL hs _).mpr fun i => h i j y hy⟩,
    supported_products_iff _ _ _ hc]
  exact ⟨fun h x hx => (mem_corrected c hs hL _).mpr (h x hx),
    fun h x hx => (mem_corrected c hs hL _).mp (h hx)⟩

abbrev Rows (E : Type) [Field E] (S : J → Finset (Exponent s l)) :=
  (i : J) → Space E (S i)

def rowBasis [Fintype J] (E : Type) [Field E] (S : J → Finset (Exponent s l)) :
    Basis ((j : J) × ↥(S j)) E (Rows E S) := Pi.basis (fun i => basis E (S i))

theorem rowBasis_apply [Fintype J] (E : Type) [Field E] (S : J → Finset (Exponent s l))
    (i : J) (x : ↥(S i)) (j : J) :
    (rowBasis E S ⟨i,x⟩ j).val = if j = i then single x.val 1 else 0 := by
  rw [rowBasis, Pi.basis_apply]
  by_cases h : j = i
  · subst j
    simpa using basis_apply E (S i) x
  · rw [Pi.single_eq_of_ne h,ite_eq_right h]; rfl

theorem rows_rank [Fintype J] (E : Type) [Field E] (S : J → Finset (Exponent s l)) :
    finrank E (Rows E S) = ∑ i, (S i).card := by
  rw [Module.finrank_pi_fintype]
  simp [dimension]

end RPH.Box
