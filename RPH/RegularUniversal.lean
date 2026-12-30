module

public import RPH.LocalRegularity
public import RPH.RegularField
public import RPH.GenericCoordinate

@[expose] public section


/-! Every extension of the coefficient field and the free coordinates of
the source can be introduced before translating and recovering the target. -/
noncomputable section
open scoped Classical TensorProduct
open IntermediateField RPH.Constants RPH.Projection RPH.GeometricField
namespace RPH.RegularConstants
variable {k p l c N : ℕ} {a : ℕ → Fin k → ℝ}
  {K F : Type} [Field K] [NumberField K] [Field F] (f : LocalFrame a K)
  (P : Split (f.W c) p l)

theorem projected_any (h : f.GoodAt c) (ρ : K →+* F) (hN : 0 < N) :
    let Y := Image.overFieldAt f P.π c N ρ
    AlgebraicIndependent F Y ∧
    ∀ x : Functions f.s F, IsAlgebraic (adjoin F (Set.range Y)) x → x ∈ adjoin F (Set.range Y) := by
  let _ : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  let Y := Image.overFieldAt f P.π c N (RingHom.id K)
  have he (E : Type) [Field E] (τ : K →+* E) :
      (fun i => changeField f.s τ (Y i)) = Image.overFieldAt f P.π c N τ := by
    funext i
    simp only [Y,Image.overFieldAt,Image.coordinatesAt,Image.laurent_generic,
      map_sum,map_mul,map_prod,change_scalar,map_zpow₀,map_pow,RingHom.id_apply]
    simp only [show ∀ j : Fin f.s, changeField f.s τ (pol (MvPolynomial.X j)) =
      pol (MvPolynomial.X j) from fun j => by rw [change_pol,MvPolynomial.map_X]]
  have hg : RegularMap (fun i => changeField f.s f.incl.toRingHom (Y i)) := by
    have hx : Image.overFieldAt f P.π c N f.incl.toRingHom = f.pullback P.π c N := by
      funext i
      simp only [Image.overFieldAt,Image.coordinatesAt,Image.laurent_generic,LocalFrame.pullback]
      rfl
    rw [he,hx]
    exact h _ _ P.onto P.rational P.kernel N hN
  dsimp only
  rw [← he F ρ]
  exact regular_up ρ f.incl.toRingHom Y hg

local notation "B" => Functions l F
local notation "AA" => Functions f.s B

def psi (ρ : K →+* F) (b : Fin p → F) (N : ℕ) : Fin k → AA :=
  let α := (algebraMap F B).comp ρ
  let Y := Image.overFieldAt f P.π c N α
  GenericBack.recover P ((algebraMap B AA).comp α)
    (fun j => Y j + algebraMap B AA (algebraMap F B (b j)))
    (fun i => algebraMap B AA (pol (MvPolynomial.X i)))

theorem psi_regular (h : f.GoodAt c) (ρ : K →+* F) (b : Fin p → F) (hN : 0 < N) :
    let _ : Algebra F AA := ((algebraMap B AA).comp (algebraMap F B)).toAlgebra
    AlgebraicIndependent F (psi f P ρ b N) ∧
    RelClosed (adjoin F (Set.range (psi f P ρ b N))) AA := by
  let _ : Algebra F AA := ((algebraMap B AA).comp (algebraMap F B)).toAlgebra
  let _ := IsScalarTower.of_algebraMap_eq (R := F) (S := B) (A := AA) fun _ => rfl
  let α := (algebraMap F B).comp ρ
  let Y := Image.overFieldAt f P.π c N α
  obtain ⟨hy,hr⟩ := projected_any f P h α hN
  obtain ⟨hx,he⟩ := GenericCoordinate.recovered P ρ b Y hy
  refine ⟨hx,fun x ha => ?_⟩
  let V := adjoin F (Set.range (psi f P ρ b N))
  let W := adjoin B (Set.range Y)
  let g : V →+* W := V.val.toRingHom.codRestrict W fun x => (he x).mpr x.property
  have hz := hr x (ha.ringHom_of_comp_eq g (RingHom.id AA) g.injective rfl)
  exact ⟨⟨x,(he x).mp hz⟩,rfl⟩

end RPH.RegularConstants
